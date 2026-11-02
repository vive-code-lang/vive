#include <cinttypes>
#include <cstdio>
#include <cstdlib>

extern "C" bool cpp_vector_splice(std::uint64_t, std::uint64_t, std::uint64_t,
                                  std::uint64_t, std::uint64_t *);

int main(int, char **argv) {
    std::uint64_t digest = 0;
    if (!cpp_vector_splice(std::strtoull(argv[2], nullptr, 10), std::strtoull(argv[3], nullptr, 10),
                           std::strtoull(argv[4], nullptr, 10), std::strtoull(argv[5], nullptr, 10), &digest))
        return 2;
    std::printf("%" PRIu64 "\n", digest);
}
