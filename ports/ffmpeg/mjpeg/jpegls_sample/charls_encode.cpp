/* Produce sample-interleaved RGB input with the independent CharLS encoder. */
#include <charls/charls.h>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <vector>

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    const auto width = static_cast<uint32_t>(std::stoul(argv[1]));
    const auto height = static_cast<uint32_t>(std::stoul(argv[2]));
    const auto bits = std::stoi(argv[3]);
    const auto near = std::stoi(argv[4]);
    const std::vector<uint8_t> picture{std::istreambuf_iterator<char>(std::cin), {}};
    if (picture.size() != static_cast<size_t>(width) * height * 3)
        return 2;
    charls::jpegls_encoder encoder;
    encoder.frame_info({width, height, bits, 3}).interleave_mode(charls::interleave_mode::sample).near_lossless(near);
    std::vector<uint8_t> encoded(encoder.estimated_destination_size());
    encoder.destination(encoded);
    const auto size = encoder.encode(picture);
    return std::fwrite(encoded.data(), 1, size, stdout) == size ? 0 : 1;
}
