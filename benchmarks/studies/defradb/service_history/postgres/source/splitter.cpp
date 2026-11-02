// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <string_view>

extern "C" std::size_t separator(const std::uint8_t *data, std::size_t size,
                                 const std::uint8_t *mark, std::size_t width) {
    const std::string_view text(reinterpret_cast<const char *>(data), size);
    const std::string_view delimiter(reinterpret_cast<const char *>(mark), width);
    std::uint32_t depth = 0;
    for (std::size_t offset = 0; offset < size; ++offset) {
        if (text[offset] == '(') {
            ++depth;
        } else if (text[offset] == ')') {
            --depth;
        } else if (depth == 0 && text.substr(offset).starts_with(delimiter)) {
            return offset;
        }
    }
    return size;
}
