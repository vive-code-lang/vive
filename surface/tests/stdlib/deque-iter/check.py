#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the borrowed deque iterator histories on Core and native C."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from native_resource_replay import replay, replay_parser


# The word ring has eight bytes and one occupancy byte per slot. An event
# identifies the originating allocation attempt, its size, and resize retirement.
INITIAL_RING = [0, 36, False]
NATIVE_EVENTS = {
    'full-pass-iter': ([36], [INITIAL_RING]),
    'early-exit-close': ([36, 72], [[0, 36, True], [1, 72, False]]),
    'alternating-meet': ([36], [INITIAL_RING]),
    'window-range-wrap': ([36], [INITIAL_RING]),
    'exhaust-reuse': ([36], [INITIAL_RING]),
    'init-refused': ([36], []),
    'early-exit-close-deny-1': ([36, 72], [INITIAL_RING]),
}


if __name__ == '__main__':
    args = replay_parser(__doc__).parse_args()
    replay(args, 'deque-iter', 'deque', NATIVE_EVENTS, [('early-exit-close', 1, [2, 0, 0, 0])])
