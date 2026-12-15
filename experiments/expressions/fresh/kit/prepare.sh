#!/usr/bin/env bash
# Extract the original text codecs without importing stack and queue clients.
set -euo pipefail
out=$1
{
  echo 'import Examples.BindingLibrary'
  echo 'import Examples.ProjectEntry'
  echo 'namespace Starter'
  echo 'abbrev Word := List Bool'
  sed -n '/^abbrev Small :=/p; /^abbrev Truth :=/p; /^abbrev Equal /p; /^theorem same /p' Examples/ExpressionLibrary.lean
  sed -n '/^def parseWord /,/^def displayResult /{ /^def displayResult /!p; }' Examples/ProjectWords.lean
  echo 'end Starter'
} >"$out/Starter.lean"
