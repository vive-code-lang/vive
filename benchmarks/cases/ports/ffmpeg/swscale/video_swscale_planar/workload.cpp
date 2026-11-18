#include "band.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    constexpr std::array<std::string_view, 3> shapes{"yuv420-rgb0", "bgr24-yuv420", "yuv420-rgb0-direct"};
    return swscale::exercise(symbol, settings, shapes);
}
