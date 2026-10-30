#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

extern "C" bool text_meter(std::uint64_t, std::uint64_t);

static std::uint64_t visit_matches(std::string_view text, std::string_view needle,
                                   bool reverse, std::uint8_t *out) {
    std::uint64_t sample = 0;
    std::size_t cursor = reverse ? text.size() : 0;
    while (true) {
        std::size_t index = cursor;
        if (!needle.empty()) {
            if (reverse) {
                index = text.substr(0,cursor).rfind(needle);
            } else {
                index = text.find(needle,cursor);
            }
            if (index == std::string_view::npos) break;
        }
        const std::uint64_t start = index, width = needle.size();
        sample = (sample * 257 + start) * 257 + width + 1;
        if (out) {
            std::memcpy(out,&start,8);
            std::memcpy(out+8,&width,8);
            out += 16;
        }
        if (!needle.empty()) {
            cursor = reverse ? index : index + needle.size();
        } else {
            if (reverse ? cursor == 0 : cursor == text.size()) break;
            do {
                if (reverse) --cursor; else ++cursor;
            } while (cursor < text.size() && (static_cast<unsigned char>(text[cursor]) & 0xc0) == 0x80);
        }
    }
    return sample;
}

extern "C" bool cpp_search(const char *raw, std::size_t size, const char *pattern,
                           std::size_t pattern_size, std::uint8_t *out, std::size_t,
                           std::uint64_t first, std::uint64_t stop, std::uint64_t from,
                           std::uint64_t last, std::uint64_t op, std::uint64_t *sample) {
    const std::string text(raw, size), needle(pattern, pattern_size);
    const auto view = std::string_view(text).substr(first, stop - first);
    const auto match = std::string_view(needle).substr(from, last - from);
    text_meter(1, 0);
    if (op >= 5) {
        *sample = visit_matches(view, match, op == 6, nullptr);
        text_meter(0, *sample);
        return visit_matches(view, match, op == 6, out) == *sample;
    }
    const auto pos = (op == 1 || op == 4) ? view.rfind(match) : view.find(match);
    const bool found = pos != std::string_view::npos;
    *sample = op == 2 ? found : found ? pos + 1 : 0;
    text_meter(0, *sample);
    if (op >= 3 && found) {
        if (pos) std::memcpy(out + 64, view.data(), pos);
        const auto tail = view.substr(pos + match.size());
        if (!tail.empty()) std::memcpy(out + 64 + pos, tail.data(), tail.size());
    }
    return true;
}
