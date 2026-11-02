#include "bench.hpp"
#include <dlfcn.h>
#include <iostream>

int main(int argc, char **argv) {
    const bool stream = argc == 5 && std::string_view(argv[4]) == "--stream";
    if (!stream && argc != 6) {
        std::cerr << "usage: driver SHAPE LIBRARY SYMBOL {CALLS SEED | --stream}\n";
        return 2;
    }
    try {
        void *library = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
        if (!library) throw std::runtime_error(dlerror());
        void *symbol = dlsym(library, argv[3]);
        if (!symbol) throw std::runtime_error(dlerror());
        auto run = [&](std::uint64_t calls, std::uint64_t seed) {
            auto result = bench::exercise(symbol, {argv[1], calls, seed});
            std::cout << result.nanoseconds << ' ' << result.checksum << std::endl;
        };
        if (stream) {
            std::uint64_t calls, seed;
            while (std::cin >> calls >> seed) run(calls, seed);
        } else {
            run(std::stoull(argv[4]), std::stoull(argv[5]));
        }
        dlclose(library);
    } catch (const std::exception &e) {
        std::cerr << argv[1] << " / " << argv[3] << ": " << e.what() << '\n';
        return 1;
    }
}
