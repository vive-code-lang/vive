/* Compare a complete RGB JPEG-LS decode using the independent CharLS library. */
#include <charls/charls.h>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <string>
#include <vector>

static uint64_t cpu_ns()
{
    timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return uint64_t(t.tv_sec)*1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1], std::ios::binary | std::ios::ate);
    if (!in)
        return 2;
    std::vector<uint8_t> source(static_cast<size_t>(in.tellg()));
    in.seekg(0);
    in.read(reinterpret_cast<char *>(source.data()), source.size());
    if (!in)
        return 2;
    const unsigned repeats = std::stoul(argv[2]);
    const unsigned count = repeats ? repeats : 1;
    size_t decoded = 0;
    const uint64_t start = cpu_ns();
    for (unsigned i = 0; i < count; i++) {
        charls::jpegls_decoder decoder(source, true);
        const auto info = decoder.frame_info();
        if (info.bits_per_sample != 8 || info.component_count != 3 ||
            decoder.interleave_mode() != charls::interleave_mode::sample)
            return 3;
        auto image = decoder.decode<std::vector<uint8_t>>();
        decoded += image.size();
        if (!repeats && std::fwrite(image.data(), 1, image.size(), stdout) != image.size())
            return 1;
    }
    if (repeats)
        std::printf("%" PRIu64 " 1 %u %u %zu\n", cpu_ns()-start, count, count, decoded);
}
