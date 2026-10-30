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

static std::uint64_t visit_segments(std::string_view text, std::string_view needle,
                                    std::uint64_t op, std::uint8_t *out) {
    const unsigned method = (op-7) & 7;
    const bool reverse = method == 1 || method == 3 || method == 5;
    const bool bounded = method == 2 || method == 3;
    std::uint64_t limit = (op-7) >> 3;
    if (limit == 255) limit = UINT64_MAX;
    bool skip_tail = method == 5;
    bool empty_end = false;
    std::size_t boundary = reverse ? text.size() : 0;
    std::size_t scan = boundary;
    std::uint64_t sample = 0;
    while (!bounded || limit) {
        std::size_t at = std::string_view::npos;
        if (!(bounded && limit == 1) && !empty_end) {
            if (!needle.empty()) {
                at = reverse ? text.substr(0,boundary).rfind(needle) : text.find(needle,boundary);
            } else {
                at = scan;
                if (reverse ? scan == 0 : scan == text.size()) {
                    empty_end = true;
                } else {
                    do {
                        if (reverse) --scan; else ++scan;
                    } while (scan < text.size() && (static_cast<unsigned char>(text[scan]) & 0xc0) == 0x80);
                }
            }
        }
        const bool final = at == std::string_view::npos;
        std::string_view part;
        if (final) {
            part = reverse ? text.substr(0,boundary) : text.substr(boundary);
        } else if (reverse) {
            const auto after = at + needle.size();
            part = text.substr(after,boundary-after);
            boundary = at;
        } else {
            const auto after = at + needle.size();
            part = text.substr(boundary,(method == 6 ? after : at)-boundary);
            boundary = after;
        }
        bool skip = part.empty() && (skip_tail || (final && (method == 4 || method == 6)));
        skip_tail = false;
        if (!skip) {
            const std::uint64_t n = part.size();
            sample = sample * 257 + n + 1;
            if (out) {
                std::memcpy(out,&n,8);
                out += 8;
                if (n) std::memcpy(out,part.data(),n);
                out += n;
            }
            if (bounded) --limit;
        }
        if (final) break;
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
    if (op >= 7) {
        *sample = visit_segments(view, match, op, nullptr);
        text_meter(0, *sample);
        return visit_segments(view, match, op, out) == *sample;
    }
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
