#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -IB extremal.py 3 4 5
python3 -IB controls.py | cmp - controls.log
python3 -IB check_interfaces.py | cmp - interface.log
python3 -IB extra.py
