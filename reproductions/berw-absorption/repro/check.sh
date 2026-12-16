#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_recurrences.py | tee check_recurrences.txt
python3 check_explicit.py | tee check_explicit.txt
python3 check_approximations.py | tee check_approximations.txt
