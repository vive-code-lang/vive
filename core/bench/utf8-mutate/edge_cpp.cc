#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

extern "C" bool text_meter(std::uint64_t, std::uint64_t);

extern "C" bool cpp_edges(const char *raw, std::size_t size, const char *pattern,
                          std::size_t pattern_size, std::uint8_t *out, std::size_t,
                          std::uint64_t first, std::uint64_t stop, std::uint64_t from,
                          std::uint64_t last, std::uint64_t op, std::uint64_t *sample) {
    const std::string text(raw, size), needle(pattern, pattern_size);
    auto view = std::string_view(text).substr(first, stop - first);
    const auto match = std::string_view(needle).substr(from, last - from);
    text_meter(1, 0);
    const bool found = (op & 1) ? view.ends_with(match) : view.starts_with(match);
    if (op < 2 || !found) {
        *sample = found;
    } else {
        if (op == 2) view.remove_prefix(match.size());
        else view.remove_suffix(match.size());
        *sample = view.size() + 1;
    }
    text_meter(0, *sample);
    if (op >= 2 && found && !view.empty()) std::memcpy(out + 64, view.data(), view.size());
    return true;
}
