#include "valid_utf8.hpp"
#include <algorithm>
#include <string>
#include <vector>
extern "C" bool text_meter(std::uint64_t, std::uint64_t);

extern "C" bool cpp_mutation(const std::uint8_t *raw, std::size_t n, std::uint8_t *dst, std::size_t room,
                             std::size_t capacity, std::size_t prefix, std::size_t first, std::size_t stop,
                             std::uint64_t op, std::size_t arg, std::uint64_t *result) {
    if (!valid_utf8(raw,n) || first > stop || stop > n ||
        (first < n && U8_IS_TRAIL(raw[first])) || (stop < n && U8_IS_TRAIL(raw[stop]))) return false;
    std::string source(reinterpret_cast<const char *>(raw),n);
    // Byte-vector capacity is observable in this workload, including below a string's SSO limit.
    std::vector<std::uint8_t> text;
    text.reserve(capacity);
    text.resize(prefix,'A');
    text_meter(1,0);
    if (op == 0) text.insert(text.end(),source.begin()+first,source.begin()+stop);
    else if (op == 1) {
        if (arg > 0x10ffff || (arg >= 0xd800 && arg <= 0xdfff)) return false;
        std::uint8_t encoded[4];
        std::size_t length = 0;
        U8_APPEND_UNSAFE(encoded,length,arg);
        text.insert(text.end(),encoded,encoded+length);
    } else if (op == 2 && text.size()+arg > text.capacity()) {
        text.reserve(std::max({text.size()+arg,text.capacity()*2,std::size_t{8}}));
    }
    *result = text.size()*33+text.capacity();
    text_meter(0,*result);
    if (room < text.size()) return false;
    std::copy(text.begin(),text.end(),dst);
    return true;
}
