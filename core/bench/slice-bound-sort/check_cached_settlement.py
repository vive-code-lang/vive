"""Compare explicit word settlement order, refusal and the original slice with Rust."""
from pathlib import Path
import sys

from check_cached_wide import check

if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]), prefix='cached_word_settlement', unit='settled', entry='settled_words')
