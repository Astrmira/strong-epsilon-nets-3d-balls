# 使用同一个 Lean 4.36.0 工具链构建基础层和实数分析层。
$ErrorActionPreference = 'Stop'
$oldToolchain = $env:ELAN_TOOLCHAIN
$oldPath = $env:Path
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        $env:Path = "$(Join-Path $HOME '.elan/bin');$env:Path"
    }
    if (-not $env:ELAN_TOOLCHAIN) {
        $installed = @(elan toolchain list)
        if ($LASTEXITCODE -ne 0) { throw '无法读取已安装的 Lean 工具链。' }
        if ($installed -match '^local-v4\.36\.0(\s|$)') {
            $env:ELAN_TOOLCHAIN = 'local-v4.36.0'
        } else {
            $env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
        }
    }
    $version = lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.36\.0,') { throw "工具链版本不符。当前为 $version" }
    function Invoke-LakeChecked {
        & lake @args
        if ($LASTEXITCODE -ne 0) { throw "Lake 验证失败（退出码 $LASTEXITCODE）。" }
    }
    function Invoke-AxiomAudit([string] $file) {
        $lines = @(& lake env lean $file)
        $code = $LASTEXITCODE
        $lines | Write-Output
        if ($code -ne 0) { throw "Lean 证明检查失败（退出码 $code）。" }
        $expected = @(Get-Content -LiteralPath $file -Encoding UTF8 | Where-Object { $_ -match '^\s*#print\s+axioms\s+' }).Count
        $fullText = $lines -join "`n"
        $seen = 0
        foreach ($m in [regex]::Matches($fullText, "(?s)'[^']+'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))")) {
            $seen++
            if (-not $m.Groups[2].Success) {
                foreach ($name in ($m.Groups[1].Value -split ',')) {
                    if ($name.Trim() -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                        throw "定理出现未经许可的公理依赖 $($name.Trim())。"
                    }
                }
            }
        }
        if ($expected -lt 1 -or $seen -ne $expected) { throw "公理清单不完整，应有 $expected 项，实际 $seen 项。" }
    }
    Write-Output '正在构建几何与概率核心库。'
    Invoke-LakeChecked build
    Invoke-AxiomAudit 'checks/Certificates.lean'
    Set-Location -LiteralPath (Join-Path $PSScriptRoot 'analysis')
    Write-Output '正在构建实数分析推论并审计最终定理。'
    Invoke-LakeChecked build
    Invoke-AxiomAudit 'checks/Axioms.lean'
} finally {
    $env:ELAN_TOOLCHAIN = $oldToolchain
    $env:Path = $oldPath
    Pop-Location
}
