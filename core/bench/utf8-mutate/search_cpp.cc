#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

extern "C" bool text_meter(std::uint64_t, std::uint64_t);

extern "C" bool cpp_search(const char *raw, std::size_t size, const char *pattern,
                           std::size_t pattern_size, std::uint8_t *out, std::size_t,
                           std::uint64_t first, std::uint64_t stop, std::uint64_t from,
                           std::uint64_t last, std::uint64_t op, std::uint64_t *sample) {
    const std::string text(raw, size), needle(pattern, pattern_size);
    const auto view = std::string_view(text).substr(first, stop - first);
    const auto match = std::string_view(needle).substr(from, last - from);
    text_meter(1, 0);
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
