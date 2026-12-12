# Dot-source this file before invoking elan, lake or the Mathlib cache on Windows.
$leanLocalDirectory = Join-Path $PSScriptRoot '.local'
$leanTemporaryDirectory = Join-Path $leanLocalDirectory 'temp'
New-Item -ItemType Directory -Path $leanTemporaryDirectory -Force | Out-Null

$env:ELAN_HOME = Join-Path $leanLocalDirectory 'elan'
$env:MATHLIB_CACHE_DIR = Join-Path $leanLocalDirectory 'mathlib-cache'
$env:TEMP = $leanTemporaryDirectory
$env:TMP = $leanTemporaryDirectory
$env:TMPDIR = $leanTemporaryDirectory
$env:GIT_CONFIG_GLOBAL = Join-Path $leanLocalDirectory 'gitconfig'
$env:GIT_CONFIG_NOSYSTEM = '1'
$env:GIT_TERMINAL_PROMPT = '0'
