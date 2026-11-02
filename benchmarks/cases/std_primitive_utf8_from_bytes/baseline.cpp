#include "scan_control.cpp"
#include <utility>

extern "C" bool text_meter(Word, Word);
extern "C" bool cpp_owned_bytes(const std::uint8_t *src, std::size_t n, std::uint8_t *dst,
                                std::size_t cap, Word action, Word cut, Word *out) {
    std::string bytes(reinterpret_cast<const char *>(src), n);
    if (!action) text_meter(1, 0);
    Word code = scan(reinterpret_cast<const std::uint8_t *>(bytes.data()), bytes.size());
    if (action && (code & 7)) return false;
    std::string text = std::move(bytes);
    if (action) text_meter(1, 0);
    if (action == 1) {
        bytes = std::move(text);
        code = bytes.size();
    } else if (action == 2) {
        const bool refused = cut < text.size() && U8_IS_TRAIL(text[cut]);
        if (!refused && cut < text.size()) text.resize(cut);
        code = text.size()*2 + refused;
    } else if (action == 3) {
        code = UINT64_MAX;
        if (!text.empty()) {
            std::size_t stop = text.size();
            UChar32 value;
            U8_PREV_UNSAFE(text.data(),stop,value);
            text.resize(stop);
            code = value;
        }
    } else if (action == 4) {
        text.clear();
        code = 0;
    }
    text_meter(0,code);
    const auto &result = action == 1 ? bytes : text;
    if (cap < result.size()) return false;
    std::memcpy(dst,result.data(),result.size());
    *out = code;
    return true;
}
