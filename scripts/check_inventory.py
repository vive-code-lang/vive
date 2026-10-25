#!/usr/bin/env python3
"""Compare a later web-tool heading extraction to the preserved inventory."""
import json
import re
import sys
from pathlib import Path

snapshot = json.loads(Path('docs/vive/data/inventory.json').read_text())['entries']
if len(sys.argv) != 2:
    raise SystemExit('Usage: python3 scripts/check_inventory.py downloaded-rendered-headings.txt')
text = Path(sys.argv[1]).read_text()
headings = [{'number': int(n), 'name': name.strip()} for n, name in re.findall(r'(?:###\s+|^)(\d+)\. ([^\n]+)', text, re.M)]
if headings != snapshot:
    raise SystemExit(f'Inventory drift: found {len(headings)} headings; inspect names/numbers before updating')
print('100 heading pairs match the preserved inventory')
