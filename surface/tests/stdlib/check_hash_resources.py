#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay checked word-map and word-set resource histories on native C."""
from native_resource_replay import replay, replay_parser


# The word map reserves eight slots for four live entries. Each slot stores
# a cached hash, key, and value (three 8-byte words) plus an occupancy byte.
MAP_RELEASED = ([200], [[0, 200, False]])
MAP_INIT_REFUSED = ([200], [])

# The word set reserves one word and one flag per slot. Metadata has two
# directory heads and one link word per slot. Dense rehash reserves the cells
# after acquiring the new metadata. Drops release metadata before cells.
SET_INITIAL = ([36, 96], [[1, 96, False], [0, 36, False]])
SET_GROWTH_REQUESTS = [36, 96, 192, 72, 768, 288]
FIRST_REHASH_RELEASES = [[0, 36, True], [1, 96, False]]
SET_EVENTS = {
    'insert-membership': SET_INITIAL,
    'take-and-remove': SET_INITIAL,
    'clear-and-reuse': SET_INITIAL,
    'reserve-growth': (SET_GROWTH_REQUESTS, [*FIRST_REHASH_RELEASES,
        [3, 72, True], [2, 192, False], [4, 768, False], [5, 288, False]]),
    'init-refused': ([36], []),
    'reserve-growth-deny-1': ([36, 96], [[0, 36, False]]),
    'reserve-growth-deny-2': ([36, 96, 192], [[1, 96, False], [0, 36, False]]),
    'reserve-growth-deny-3': ([36, 96, 192, 72], [[2, 192, False], [1, 96, False], [0, 36, False]]),
    'reserve-growth-deny-4': ([36, 96, 192, 72, 768], [*FIRST_REHASH_RELEASES,
        [2, 192, False], [3, 72, False]]),
    'reserve-growth-deny-5': (SET_GROWTH_REQUESTS, [*FIRST_REHASH_RELEASES,
        [4, 768, False], [2, 192, False], [3, 72, False]]),
}
SET_DENIALS = [
    ('reserve-growth', 1, [1, 0, 0, 0]),
    ('reserve-growth', 2, [2, 0, 0, 0]),
    ('reserve-growth', 3, [2, 0, 0, 0]),
    ('reserve-growth', 4, [2, 0, 0, 0]),
    ('reserve-growth', 5, [2, 0, 0, 0]),
]
PACKETS = {
    'hashmap-drain': ('hashmap', {
        'partial-drain-finish-refused': MAP_RELEASED,
        'full-drain-emptied-map': MAP_RELEASED,
        'init-refused': MAP_INIT_REFUSED,
    }, ()),
    'hashmap-into': ('hashmap', {
        'converted-and-released': MAP_RELEASED,
        'emptied-then-released': MAP_RELEASED,
        'init-refused': MAP_INIT_REFUSED,
    }, ()),
    'hashmap-pair': ('hashmap', {
        'drain-complete-order-a': MAP_RELEASED,
        'drain-complete-order-b': MAP_RELEASED,
        'into-complete-order-a': MAP_RELEASED,
        'into-complete-order-b': MAP_RELEASED,
        'drain-release-early': MAP_RELEASED,
        'into-release-early': MAP_RELEASED,
        'init-refused': MAP_INIT_REFUSED,
    }, ()),
    'hashset': ('hashset', SET_EVENTS, SET_DENIALS),
}


if __name__ == '__main__':
    parser = replay_parser(__doc__)
    parser.add_argument('packet', choices=PACKETS)
    args = parser.parse_args()
    facade, events, denials = PACKETS[args.packet]
    replay(args, args.packet, facade, events, denials, append_to_facade=args.packet == 'hashmap-pair')
