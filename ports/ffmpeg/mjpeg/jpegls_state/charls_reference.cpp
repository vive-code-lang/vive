/* Decode with CharLS and express samples in FFmpeg's gray/RGB rawvideo layout. */
#include <charls/charls.h>
#include <cstdio>
#include <fstream>
#include <iterator>
#include <vector>

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    std::ifstream file(argv[1], std::ios::binary);
    std::vector<uint8_t> encoded{std::istreambuf_iterator<char>(file), {}};
    try {
        charls::jpegls_decoder decoder(encoded, true);
        const auto info = decoder.frame_info();
        const auto mode = decoder.interleave_mode();
        auto raw = decoder.decode<std::vector<uint8_t>>();
        const unsigned bytes = (info.bits_per_sample + 7) / 8;
        const size_t pixels = static_cast<size_t>(info.width) * info.height;
        const size_t channels = info.component_count;
        if (raw.size() != pixels * channels * bytes || (channels != 1 && channels != 3))
            return 3;
        std::fprintf(stderr, "%u %u %d %zu %d %d\n", info.width, info.height, info.bits_per_sample,
                     channels, static_cast<int>(mode), decoder.near_lossless());
        std::vector<uint8_t> picture(raw.size());
        for (size_t p = 0; p < pixels; ++p) {
            for (size_t c = 0; c < channels; ++c) {
                size_t plain = (mode == charls::interleave_mode::none ? c*pixels + p : p*channels + c) * bytes;
                size_t packed = (p*channels+c)*bytes;
                unsigned sample = raw[plain];
                if (bytes == 2)
                    sample |= static_cast<unsigned>(raw[plain+1]) << 8;
                sample <<= bytes*8-info.bits_per_sample;
                picture[packed] = sample;
                if (bytes == 2)
                    picture[packed+1] = sample >> 8;
            }
        }
        return std::fwrite(picture.data(), 1, picture.size(), stdout) == picture.size() ? 0 : 1;
    } catch (const charls::jpegls_error& e) {
        std::fprintf(stderr, "%d %s\n", e.code().value(), e.what());
        return 4;
    }
}
