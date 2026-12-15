set -eu
d=$(cd "$(dirname "$0")" && pwd)
check_postcard() {
  local actual
  actual=$(python3 scripts/forms-project.py run "$d/Postcard.forms" postcard "$1" "$2" "$3")
  printf '%s\n' "$actual"
  test "$actual" = "$4"
}
check_postcard - 10 0011 "word 001010, tape 1, saved 11"
check_postcard 10 - 101 "word 10010011, tape -, saved 11"
check_postcard 10 - 10 "exhausted, saved 11"
