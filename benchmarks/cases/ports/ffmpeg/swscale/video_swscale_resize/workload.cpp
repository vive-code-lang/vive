#include "band.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    constexpr std::array<std::string_view, 4> shapes{"nearest-gray", "nearest-rgba", "bilinear-gray", "bicubic-gray"};
    return swscale::exercise(symbol, settings, shapes);
}
