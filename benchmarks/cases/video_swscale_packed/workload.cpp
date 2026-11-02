#include "band.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    constexpr std::array<std::string_view, 4> shapes{"gray-rgba", "rgb24-rgba", "rgba-rgb24", "rgba-gray"};
    return swscale::exercise(symbol, settings, shapes);
}
