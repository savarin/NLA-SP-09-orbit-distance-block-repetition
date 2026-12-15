#!/usr/bin/env python3
"""Build the project through the bounded local helper; optional arguments are Lake targets."""
import os
from pathlib import Path
import sys

helper = Path(__file__).resolve().with_name('lean_local.py')
os.execv(sys.executable, [sys.executable, '-B', str(helper), 'lake', 'build', *sys.argv[1:]])
