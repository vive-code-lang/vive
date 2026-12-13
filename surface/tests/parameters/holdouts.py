"""Observe the later mixed-width parameter histories through typed entries."""
from pathlib import Path

from core.tests.integration.reference_cases import Call, check_calls
from core.tests.integration.scalar_cases import CORE
from surface.tests.fixtures.word_outcomes import check_outcomes

SOURCE = Path(__file__).with_name('checked.vive')

# Literal expectations exercise helper-local propagation, duplicate actuals,
# mixed tag/payload widths and the first overflowing scalar payload.
CASES = [
 ('propagate',[False,0],[1,0]),('propagate',[True,0],[0,0]),
 ('propagate',[False,3],[1,3]),('propagate',[True,3],[0,3]),
 ('alias',[0],[0,0]),('alias',[3],[0,3]),
 ('widths',[True,0],[1,0]),('widths',[True,3],[1,3]),
 ('widths',[False,0],[0,2]),('widths',[False,1],[0,3]),
 ('widths',[False,2],None),('widths',[False,3],None),
]
STANDALONE_CASES = [
 ('project',[0,3,3],{'status':'ok','value':0}),
 ('project',[1,3,3],{'status':'ok','value':3}),
 ('project',[2,1,2],{'status':'ok','value':3}),
 ('project',[2,2,2],{'status':'trap'}),
 ('flip',[False],{'status':'ok','value':True}),
 ('flip',[True],{'status':'ok','value':False}),
]


def replay(flags=('-O2',)):
    for entry in ('propagate', 'alias', 'widths'):
        rows = [dict(inputs=list(map(int, args)), expected=dict(
            status='returned' if value is not None else 'trap', words=value or []))
            for name, args, value in CASES if name == entry]
        check_outcomes(SOURCE, entry, 2, rows, flags)
    calls = [Call(name, tuple(args), expected.get('value')) for name, args, expected in STANDALONE_CASES]
    check_calls(SOURCE, calls, CORE)


if __name__ == '__main__':
    for flags in (['-O0'], ['-O2'], ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']):
        replay(flags)
        print(f"Matched {len(CASES)} mixed-width outcomes and {len(STANDALONE_CASES)} direct calls.")
