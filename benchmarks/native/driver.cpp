#include "bench.hpp"
#include <cerrno>
#include <cstdlib>
#include <dlfcn.h>
#include <iostream>
#include <system_error>
#include <sys/wait.h>
#include <unistd.h>

// Each shape inherits the freshly loaded provider, then runs both checks in
// its own address space. A failing shape cannot change the next fixture.
static void check_shape(void *library, void *symbol, const char *shape, std::uint64_t seed, int index) {
    const pid_t child = fork();
    if (child < 0) throw std::system_error(errno, std::generic_category(), "fork");
    if (child == 0) {
        std::uint64_t calls = 0;
        try {
            bench::exercise(symbol, {shape, calls, seed});
            calls = 1;
            const auto result = bench::exercise(symbol, {shape, calls, seed});
            dlclose(library);
            std::cout << index << " ok " << result.checksum << std::endl;
        } catch (const std::exception &e) {
            std::string detail = e.what();
            std::replace(detail.begin(), detail.end(), '\n', ' ');
            std::replace(detail.begin(), detail.end(), '\r', ' ');
            std::cout << index << " error calls " << calls << ": " << detail << std::endl;
        }
        std::exit(0);
    }
    int status;
    while (waitpid(child, &status, 0) < 0) {
        if (errno != EINTR) throw std::system_error(errno, std::generic_category(), "waitpid");
    }
    if (WIFSIGNALED(status))
        std::cout << index << " error signal " << WTERMSIG(status) << std::endl;
    else if (WEXITSTATUS(status) != 0)
        std::cout << index << " error exit " << WEXITSTATUS(status) << std::endl;
}

int main(int argc, char **argv) {
    const bool stream = argc == 5 && std::string_view(argv[4]) == "--stream";
    const bool checks = argc >= 7 && std::string_view(argv[1]) == "--check" && std::string_view(argv[5]) == "--";
    if (!checks && !stream && argc != 6) {
        std::cerr << "usage: driver SHAPE LIBRARY SYMBOL {CALLS SEED | --stream}\n";
        std::cerr << "       driver --check LIBRARY SYMBOL SEED -- SHAPE [SHAPE ...]\n";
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
        if (checks) {
            const auto seed = std::stoull(argv[4]);
            for (int i = 6; i < argc; ++i) check_shape(library, symbol, argv[i], seed, i - 6);
        } else if (stream) {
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
