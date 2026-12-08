# Source from Bash for interactive Metamath, mmj2 and Informath sessions.
_godement_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
export INFORMATH_ROOT="$_godement_root/informath"
export STACK_ROOT="$_godement_root/.local/stack"
export GF_LIB_PATH="$_godement_root/.local/gf/gf-rgl-20260403"
export LD_LIBRARY_PATH="$_godement_root/.local/gf/usr/lib:$_godement_root/.local/compat/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PATH="$_godement_root/.local/bin:$_godement_root/.local/gf/usr/bin:$_godement_root/.local/parser-tools/usr/bin:$PATH"
unset _godement_root
