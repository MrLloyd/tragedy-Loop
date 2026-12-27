# 仅更新证明用权重。图中有环、悬空地址或独立上界检查失败时保留原文件。
$ErrorActionPreference = "Stop"
$priorEncoding = $OutputEncoding
$priorConsole = [Console]::OutputEncoding
$priorPath = $env:PATH
Push-Location -LiteralPath (Join-Path $PSScriptRoot "..\..")
try {
    $OutputEncoding = [Text.UTF8Encoding]::new($false)
    [Console]::OutputEncoding = $OutputEncoding
    $local = Join-Path (Get-Location).Path "..\.tools\lean-4.19.0-windows\bin"
    if (Test-Path -LiteralPath $local) {
        $env:PATH = "$local;$priorPath"
    }
    lake build Rules.FinaleRound
    if ($LASTEXITCODE -ne 0) { throw "实际控制图未通过编译" }
    $proposal = @'
import Rules.FinaleRound
open Rule Rule.Space.Cost
#eval show IO Unit from do
  let t ← IO.ofExcept (certify Round.program)
  unless covers Round.program t && bounds Round.program t do
    throw (IO.userError "目标或代价未覆盖")
  IO.println (reprStr t)
'@ | lake env lean --stdin
    if ($LASTEXITCODE -ne 0) { throw "拒绝未认证自动图" }
    $table = ($proposal -join "`n ").Trim()
    if (-not ($table.StartsWith("[(") -and $table.EndsWith(")]"))) {
        throw "提议包含额外输出，请排查警告"
    }
    $file = Join-Path (Get-Location).Path "Rules\FinaleCost.lean"
    $code = (Get-Content -LiteralPath $file -Raw -Encoding utf8).Replace("`r`n","`n")
    $tag = "def weights : Table :=`n"
    $i = $code.IndexOf($tag,[StringComparison]::Ordinal)
    $j = $code.IndexOf("`n`nset_option",[StringComparison]::Ordinal)
    if ($i -lt 0 -or $j -le $i) { throw "权重表边界已变" }
    $result = $code.Substring(0,$i + $tag.Length) + "  " + $table + $code.Substring($j)
    if ($code -cne $result) {
        $result | lake env lean --stdin
        if ($LASTEXITCODE -ne 0) { throw "Lean 内核拒绝提议，保留原证明" }
        Set-Content -LiteralPath $file -Value $result -Encoding utf8NoBOM -NoNewline
    }
    lake build Rules.FinaleCost
    if ($LASTEXITCODE -ne 0) { throw "自动下降证明构建失败" }
} finally {
    $env:PATH = $priorPath
    [Console]::OutputEncoding = $priorConsole
    $OutputEncoding = $priorEncoding
    Pop-Location
}
