#include "band.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    constexpr std::array<std::string_view, 2> shapes{"yuv420-rgb0", "bgr24-yuv420"};
    return swscale::exercise(symbol, settings, shapes);
}
