"""Exercise the native query bridge with full-width words and unchanged outputs on refusal."""
import argparse
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from .native_words import build_export, check_frame

from ..unit.query_policy import MAX, backward, limit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core', type=Path, help='Core directory with a built nativeC')
    args = parser.parse_args()
    word = (0, 1, 2, 2**63, MAX)
    with TemporaryDirectory() as directory:
        for entry, symbol, fields, oracle in [
            ('limit_action', 'vive_limit_action', [(0, 1, MAX), word, word, word, word], limit),
            ('backward_next', 'vive_backward_next', [(0, 1, 2**63, MAX), word, (0, 1, MAX), word], backward),
        ]:
            _, function = build_export(args.core.resolve(), Path(directory), 'native_query/borrowed.vive', entry, symbol)
            for raw in product(*fields):
                frame = list(raw)
                check_frame(function, frame, oracle(frame))
            prefix = [MAX] * len(fields)
            for n in range(len(fields)):
                check_frame(function, prefix[:n], None)
            # These frames succeed before the extra words are supplied.
            trailing = [0, MAX, 0, MAX, MAX] if entry == 'limit_action' else [1, 0, 0, 1]
            check_frame(function, trailing + [17, 29], oracle(trailing))
    print('Borrowed query frames preserve unsigned actions, refuse short inputs and ignore trailing words.')


if __name__ == '__main__':
    main()
