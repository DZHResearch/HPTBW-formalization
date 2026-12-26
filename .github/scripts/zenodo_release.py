"""Package and publish the eight HPT–BW proof snapshots for a GitHub release."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.error import HTTPError
from urllib.parse import quote, urlencode, urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


REPO = "DZHResearch/HPTBW-formalization"
REPO_URL = f"https://github.com/{REPO}"
GITHUB = "https://api.github.com"
ZENODO = "https://zenodo.org"
ANCHOR = "/api/records/25653234"
PARENT = "25653233"
CONCEPT_DOI = f"10.5281/zenodo.{PARENT}"
RDM_JSON = "application/vnd.inveniordm.v1+json"
BRANCHES = ("main", "p2", "p3", "p4", "p5", "a1", "a2", "a3")


class NoRedirect(HTTPRedirectHandler):
    """Keep API credentials on the explicitly selected service."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api(host, path, *, token="", method="GET", payload=None, file=None,
        accept="application/json"):
    url = host + path if path.startswith("/") else path
    parsed = urlsplit(url)
    if (parsed.scheme, parsed.netloc) != ("https", urlsplit(host).netloc):
        raise RuntimeError("Unexpected API host")
    headers = {"Accept": accept, "User-Agent": "HPTBW-release-archive/1.0"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data = None
    if payload is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(payload).encode()
    if file is not None:
        headers["Content-Type"] = "application/octet-stream"
        headers["Content-Length"] = str(file.stat().st_size)
    try:
        if file is not None:
            with file.open("rb") as content:
                return api_response(Request(url, content, headers, method=method))
        return api_response(Request(url, data, headers, method=method))
    except HTTPError as error:
        # The server may echo request details. Report only the method and status.
        raise RuntimeError(f"{method} {parsed.path}: HTTP {error.code}") from None


def api_response(request):
    with build_opener(NoRedirect()).open(request, timeout=120) as response:
        body = response.read()
    return json.loads(body) if body else None


def git(*args, text=False):
    output = subprocess.check_output(["git", *args])
    return output.decode("utf-8").strip() if text else output


def package_release(tag, destination):
    release = api(
        GITHUB, f"/repos/{REPO}/releases/tags/{quote(tag, safe='')}",
        token=os.environ["GH_TOKEN"],
    )
    if release["draft"] or release["prerelease"] or not release["published_at"]:
        raise RuntimeError(f"{tag} is not a published formal Release")
    main_revision = git("rev-parse", "--verify", f"refs/tags/{tag}^{{commit}}", text=True)
    event_revision = os.environ.get("GITHUB_SHA")
    if os.environ.get("GITHUB_EVENT_NAME") == "release" and event_revision != main_revision:
        raise RuntimeError("The tag has moved since the Release event")
    git("merge-base", "--is-ancestor", main_revision, "refs/remotes/origin/main")
    package(release, main_revision, destination)


def comparator_references(files):
    workflow = files[".github/workflows/lean.yml"].decode()
    if "python3 verification/prepare_challenge.py" in workflow:
        with TemporaryDirectory() as scratch:
            checkout = Path(scratch)
            for name, data in files.items():
                if name.startswith("HPTBW/") or name == "verification/prepare_challenge.py":
                    target = checkout / name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(data)
            git_dir = git("rev-parse", "--absolute-git-dir", text=True)
            subprocess.run(
                [sys.executable, "verification/prepare_challenge.py"],
                cwd=checkout, env={**os.environ, "GIT_DIR": git_dir, "GIT_WORK_TREE": scratch},
                check=True,
            )
            return {
                path.relative_to(checkout).as_posix(): path.read_bytes().replace(b"\r\n", b"\n")
                for path in [checkout / "Challenge.lean", *(checkout / "Challenge").rglob("*.lean")]
            }

    command = re.search(r"git show (\S+) \| sed '([^']+)' > Challenge\.lean", workflow)
    if not command:
        raise RuntimeError("Could not locate the workflow's Comparator reference")
    reference, substitutions = command.groups()
    source = git("show", reference).decode()
    for substitution in substitutions.split("; "):
        operation, pattern, replacement, flags = substitution.split("/")
        if operation != "s" or flags:
            raise RuntimeError("Unsupported Comparator import substitution")
        source, count = re.subn(pattern, lambda _: replacement, source, flags=re.M)
        if count != 1:
            raise RuntimeError(f"Comparator import matched {count} times: {pattern}")
    return {"Challenge.lean": source.encode()}


def package(release, main_revision, destination):
    tag = release["tag_name"]
    published_at = release["published_at"]
    safe_tag = re.sub(r"[^A-Za-z0-9._-]", "_", tag)[:80]
    archive_name = f"HPTBW-Lean-{safe_tag}-{release['id']}"
    manifest = {
        "release": {
            "id": release["id"],
            "tag": tag,
            "url": f"{REPO_URL}/releases/tag/{quote(tag, safe='/')}",
            "published_at": published_at,
        },
        "concept_doi": CONCEPT_DOI,
        "proofs": {},
    }
    bundle = {}
    for branch in BRANCHES:
        label = "P1" if branch == "main" else branch.upper()
        revision = main_revision if branch == "main" else git(
            "rev-parse", "--verify", f"refs/remotes/origin/{branch}^{{commit}}", text=True,
        )
        with ZipFile(io.BytesIO(git("archive", "--format=zip", revision))) as snapshot:
            files = {info.filename: snapshot.read(info) for info in snapshot.infolist()
                     if not info.is_dir()}
        references = comparator_references(files)
        audit = files["verification/TheoremAudit.lean"].decode()
        workflow = files[".github/workflows/lean.yml"].decode()
        replay = re.search(r"--run (verification/\S+\.lean)", workflow)[1]
        if replay not in files:
            raise RuntimeError(f"Missing kernel replay in {label}: {replay}")
        manifest["proofs"][label] = {
            "branch": branch,
            "commit": revision,
            "lean_toolchain": files["lean-toolchain"].decode().strip(),
            "theorems": re.findall(r"^#print axioms (\S+)", audit, re.M),
            "kernel_replay": replay,
        }
        bundle.update({f"{label}/{name}": data for name, data in files.items()})
        bundle.update({f"references/{label}/{name}": data for name, data in references.items()})
        print(f"{label} {revision}: {len(files)} source files")

    bundle["manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    bundle["README.md"] = (
        "# HPT–BW Lean proof archive\n\n"
        f"GitHub release: {manifest['release']['url']}\n\n"
        "P1 is the Release tag. P2–P5 and A1–A3 are the respective branch tips "
        "fetched for this workflow run. See manifest.json for the exact commits.\n\n"
        "Each proof directory includes its Lean toolchain, lock file and verification scripts. "
        "Use that directory's README and .github/workflows/lean.yml to build and audit it. "
        "For Comparator, copy the contents of references/<proof>/ into the proof directory "
        "in place of the workflow step that prepares the reference from Git history. "
        "The archive records the inputs and does not rerun the Lean checks.\n\n"
        "Use sha256sum -c SHA256SUMS to verify the extracted files.\n\n"
        "All rights reserved for original materials by Zhouhao Dai. Public access is "
        "provided for reading and verification. Third-party materials retain their original "
        "licenses, including CC BY 4.0 for Creedon, Deconinck and Trichtchenko (2021), "
        "https://doi.org/10.3390/fluids6040136.\n"
    ).encode()
    bundle["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(bundle.items())
    ).encode()
    destination.mkdir(parents=True, exist_ok=True)
    archive = destination / f"{archive_name}.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=6) as output:
        for name, data in sorted(bundle.items()):
            entry = ZipInfo(f"{archive_name}/{name}")
            entry.external_attr = 0o100644 << 16
            output.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=6)
    with ZipFile(archive) as output:
        damaged = output.testzip()
        if damaged:
            raise RuntimeError(f"Damaged archive entry: {damaged}")
    print(f"Packaged {len(bundle)} files in {archive}")


def zenodo(token, method, path, **kwargs):
    return api(ZENODO, path, token=token, method=method, accept=RDM_JSON, **kwargs)


def records(token, path):
    while path:
        page = zenodo(token, "GET", path)
        yield from page["hits"]["hits"]
        path = page["links"].get("next")


def check_series(record):
    if record["parent"]["id"] != PARENT:
        raise RuntimeError("Zenodo returned a record from a different DOI series")


def release_matches(record, release):
    return any(
        link["identifier"] == release["url"]
        for link in record["metadata"].get("related_identifiers", [])
    )


def file_matches(entry, file, checksum):
    return (entry.get("status") in (None, "completed")
            and entry["key"] == file.name
            and entry.get("checksum") == checksum
            and entry.get("size") == file.stat().st_size)


def report(record):
    doi = record["pids"]["doi"]["identifier"]
    message = f"Zenodo archive: https://doi.org/{doi} (series {CONCEPT_DOI})"
    print(message)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(summary).open("a", encoding="utf-8") as output:
            output.write(message + "\n")


def publish(destination):
    token = os.environ.get("ZENODO_TOKEN")
    if not token:
        raise RuntimeError("Set the ZENODO_TOKEN repository secret before running publication")
    archive, = destination.glob("*.zip")
    with ZipFile(archive) as content:
        manifest = json.loads(content.read(f"{archive.stem}/manifest.json"))
    release = manifest["release"]
    if manifest["concept_doi"] != CONCEPT_DOI or not release["url"].startswith(
        f"{REPO_URL}/releases/tag/",
    ):
        raise RuntimeError("Unexpected project in the archive manifest")
    with archive.open("rb") as content:
        sha256 = hashlib.file_digest(content, "sha256").hexdigest()
    with archive.open("rb") as content:
        md5 = "md5:" + hashlib.file_digest(content, "md5").hexdigest()

    latest = zenodo(token, "GET", f"{ANCHOR}/versions/latest")
    check_series(latest)
    existing = latest if release_matches(latest, release) else next(
        (record for record in records(token, f"{ANCHOR}/versions")
         if release_matches(record, release)), None,
    )
    if existing:
        check_series(existing)
        report(existing)
        return

    # An unfinished draft from this release is safe to resume. Do not change
    # drafts created manually or by an earlier release.
    query = urlencode({"q": f'parent.id:"{PARENT}"', "allversions": "true"})
    drafts = [record for record in records(token, f"/api/user/records?{query}")
              if not record["is_published"]]
    if drafts:
        draft, = drafts
        check_series(draft)
        if not release_matches(draft, release) or sha256 not in draft["metadata"]["description"]:
            raise RuntimeError("An existing Zenodo draft needs review before publishing this archive")
    else:
        draft = zenodo(token, "POST", f"/api/records/{latest['id']}/versions", payload={})
        check_series(draft)

    draft_path = f"/api/records/{draft['id']}/draft"
    if not release_matches(draft, release):
        metadata = draft["metadata"]
        metadata["resource_type"] = {"id": metadata["resource_type"]["id"]}
        metadata["version"] = release["tag"]
        metadata["publication_date"] = release["published_at"][:10]
        metadata["description"] = (
            "<p>Lean 4 proof snapshots for P1–P5 and A1–A3. The archive contains "
            "eight source trees, pinned dependencies, verification workflows, "
            "Comparator references, and a manifest of the exact Git commits.</p>"
            f"<p>Archive SHA-256: <code>{sha256}</code></p>"
        )
        related = [link for link in metadata.get("related_identifiers", [])
                   if not link["identifier"].startswith(f"{REPO_URL}/releases/tag/")]
        related.append({
            "identifier": release["url"], "scheme": "url",
            "relation_type": {"id": "issupplementto"},
        })
        metadata["related_identifiers"] = related
        zenodo(token, "PUT", draft_path, payload={
            "metadata": metadata, "custom_fields": draft.get("custom_fields", {}),
            "access": {"record": "public", "files": "public"}, "files": {"enabled": True},
        })

    files_path = f"{draft_path}/files"
    files = zenodo(token, "GET", files_path)["entries"]
    if any(entry["key"] != archive.name for entry in files):
        raise RuntimeError("Zenodo draft contains a file from another archive")
    file_path = f"{files_path}/{quote(archive.name, safe='')}"
    if not files:
        zenodo(token, "POST", files_path, payload=[{"key": archive.name}])
    if not files or files[0]["status"] == "pending":
        zenodo(token, "PUT", f"{file_path}/content", file=archive)
        zenodo(token, "POST", f"{file_path}/commit")
    entry, = zenodo(token, "GET", files_path)["entries"]
    if not file_matches(entry, archive, md5):
        raise RuntimeError("Zenodo file checksum or size differs from the local archive")

    published = zenodo(token, "POST", f"{draft_path}/actions/publish")
    check_series(published)
    if not published["is_published"] or not release_matches(published, release):
        raise RuntimeError("Zenodo has not confirmed the publication")
    report(published)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("package", "publish"))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.action == "package":
        package_release(os.environ["RELEASE_TAG"], args.destination)
    else:
        publish(args.destination)
