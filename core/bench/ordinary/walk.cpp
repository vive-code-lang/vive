#include <cstdint>
#include <span>

extern "C" bool walk(std::uint64_t* data, std::uint64_t length, bool short_case,
                     std::uint64_t* final_cursor, std::uint64_t* final_digest) {
    std::span<std::uint64_t> table(data, length);
    std::uint64_t successor = 1;
    for (std::uint64_t i = 0; i < 4096; ++i) {
        if (i >= table.size()) return false;
        table[i] = successor;
        successor += 5;
        if (successor >= 4096) successor -= 4096;
    }

    std::uint64_t cursor = short_case ? 17 : 197;
    std::uint64_t remaining = short_case ? 8191 : 4194303;
    std::uint64_t digest = 0;
    do {
        if (cursor >= table.size()) return false;
        cursor = table[cursor];
        digest = 33 * digest + cursor;
    } while (--remaining);
    *final_cursor = cursor;
    *final_digest = digest;
    return true;
}
