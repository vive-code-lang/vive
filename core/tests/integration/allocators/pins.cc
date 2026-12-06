// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define VIVE_CPP_SPANS
#include "pins.h"
#include <array>
#include <cassert>

namespace v = vive::borrowed;

extern "C" void edit_columns(uint32_t *ids, uint16_t *tags) {
    vv_val_Book book;
    v::mutview<uint32_t> keys;
    v::mutview<uint16_t> flags;
    static_assert(!std::is_invocable_v<decltype(v::vive_columns), vv_val_Book&&, uint64_t,
                                      decltype(keys)&, decltype(flags)&>);
    static_assert(!std::is_invocable_v<decltype(v::vive_key_views), std::array<uint32_t, 2>,
                                      v::view<uint8_t>&, v::view<uint32_t>&>);
    assert(v::vive_open_book(book));
    assert(!v::vive_columns(book, 3, keys, flags) && book && keys.empty() && flags.empty());
    assert(v::vive_columns(book, 2, keys, flags));
    assert(keys.data() == ids && flags.data() == tags && keys.size() == 2 && flags.size() == 2);
    keys[1] = 71;
    flags[0] = 82;
    const auto [octets, first] = v::get_if<v::vive_key_views>(keys).value();
    assert(octets.size() == 8 && first.size() == 1 && first[0] == 23);
}
