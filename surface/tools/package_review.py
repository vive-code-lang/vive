"""Compare checked public procedures and their callers in two package trees."""
import argparse
import json
from pathlib import Path
import sys

from core.tools.packages.comparison import review
from core.tools.packages.manifest import encode


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old', type=Path)
    parser.add_argument('new', type=Path)
    parser.add_argument('--feature', action='append', default=[])
    parser.add_argument('--explain-calls', action='store_true', help='compare checked direct call slots and exits')
    parser.add_argument('--explain-steps', action='store_true', help='compare checked slots, exits and instructions')
    parser.add_argument('--check-contracts', action='store_true', help='exit 1 on public contract changes')
    args = parser.parse_args(argv)
    try:
        report = review(args.old, args.new, args.feature, explain_calls=args.explain_calls,
                        explain_steps=args.explain_steps)
    except (ValueError, OSError, KeyError) as error:
        print(json.dumps(dict(status='rejected', message=str(error))), file=sys.stderr)
        return 2
    print(encode(report))
    return int(args.check_contracts and bool(report['changed_contracts']))


if __name__ == '__main__':
    sys.exit(main())
