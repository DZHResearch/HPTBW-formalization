param(
  [Parameter(Mandatory)][ValidatePattern('^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$')][string]$Module,
  [Parameter(Mandatory)][string[]]$Theorems
)
$ErrorActionPreference = 'Stop'
Set-Location (Split-Path $PSScriptRoot -Parent)
$opts = @()
if (Test-Path .lake/local-overrides.json) { $opts = @('--packages=.lake/local-overrides.json') }
$dest = ".lake/stage-$Module"
$decls = @("import HPTBW.$Module")
foreach ($t in $Theorems) {
  if ($t -notmatch '^[\p{L}_][\p{L}\p{N}_.]*$') { throw "Invalid declaration $t" }
  $decls += "#check $t"
  $decls += "#print axioms $t"
}
$decls | Set-Content "$dest.lean" -Encoding utf8
function Invoke-StageCheck([string]$log,[string[]]$lakeArgs) {
  & lake @opts @lakeArgs *> $log
  if ($LASTEXITCODE -ne 0) {
    Select-String -Path $log -Pattern 'error|failed' -Context 0,3 | Select-Object -First 2
    throw "See $log"
  }
}
Invoke-StageCheck "$dest.build" @('build',"HPTBW.$Module")
Invoke-StageCheck "$dest.audit" @('env','lean',"$dest.lean")
$proofs = @(Get-Content "$dest.audit" | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
if ($proofs.Count -ne $Theorems.Count) { throw "Review $dest.audit" }
foreach ($line in $proofs) {
  if ($line -match 'depends on axioms: \[(.*)\]') {
    foreach ($ax in ($Matches[1] -split ', ')) {
      if ($ax -notin @('propext','Classical.choice','Quot.sound')) { throw "Inspect $ax" }
    }
  } elseif ($line -notmatch 'does not depend on any axioms') { throw "Review $line" }
}
$proofs
Write-Output "Inspect full types in $dest.audit before accepting the stage."
