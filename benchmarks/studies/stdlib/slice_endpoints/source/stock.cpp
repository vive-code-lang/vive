#include <cstddef>
#include <cstdint>
#include <span>

struct Owner {
    const std::uint64_t* data;
    std::size_t len;
};

struct View {
    const Owner* data;
    std::size_t len;

    std::span<const Owner> cells() const { return {data, len}; }
};

extern "C" std::uintptr_t first_endpoint(const View* view) {
    const auto cells = view->cells();
    return cells.empty() ? 0 : reinterpret_cast<std::uintptr_t>(&cells.front());
}

extern "C" std::uintptr_t last_endpoint(const View* view) {
    const auto cells = view->cells();
    return cells.empty() ? 0 : reinterpret_cast<std::uintptr_t>(&cells.back());
}

extern "C" std::uintptr_t empty_endpoint(const View* view) {
    return view->cells().empty();
}
