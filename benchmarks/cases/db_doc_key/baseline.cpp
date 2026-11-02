// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"
#include <cstring>

extern "C" bool cpp_db_doc_key(std::uint8_t *out, std::size_t cap, std::uint64_t id,
                               std::uint64_t alias, std::uint64_t *used) {
    if (!byte_abi::with_result(out, cap, used) || alias > 1) return false;
    std::uint8_t key[15] = {'/','d','/',static_cast<std::uint8_t>(alias ? 'r' : 's')};
    std::size_t n = 4;
    if (id) {
        key[n++] = '/';
        if (id < 240) key[n++] = id;
        else if (id <= 2287) {
            id -= 240;
            key[n++] = 240 + (id >> 8);
            key[n++] = static_cast<std::uint8_t>(id);
        } else {
            unsigned width = 0;
            for (auto part = id; part; part >>= 8) ++width;
            key[n++] = 247 + width;
            for (unsigned i = width; i > 0; --i) key[n++] = id >> (8*(i-1));
        }
    }
    if (alias) key[n++] = '/';
    if (cap < n) return false;
    std::memcpy(out, key, n);
    *used = n;
    return true;
}
