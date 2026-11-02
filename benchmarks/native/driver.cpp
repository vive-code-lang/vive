#include "bench.hpp"
#include <dlfcn.h>
#include <iostream>

int main(int argc, char **argv) {
    if (argc != 6) {
        std::cerr << "usage: driver SHAPE LIBRARY SYMBOL CALLS SEED\n";
        return 2;
    }
    try {
        void *library = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
        if (!library) throw std::runtime_error(dlerror());
        void *symbol = dlsym(library, argv[3]);
        if (!symbol) throw std::runtime_error(dlerror());
        auto result = bench::exercise(symbol, {argv[1], std::stoull(argv[4]), std::stoull(argv[5])});
        std::cout << result.nanoseconds << ' ' << result.checksum << '\n';
        dlclose(library);
    } catch (const std::exception &e) {
        std::cerr << argv[1] << " / " << argv[3] << ": " << e.what() << '\n';
        return 1;
    }
}
