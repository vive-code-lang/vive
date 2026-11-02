#include <stdint.h>
#include <stdio.h>

int main(void)
{
    uint8_t storage[80];
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof(storage); i++)
        storage[i] = (uint8_t)(13 + 37 * i);

    for (unsigned align = 0; align < 8; align++) {
        for (uint64_t n = 0; n <= 65; n++) {
            vv_bytes view = {storage + align, n};
            uint64_t needles[] = {
                0, 58, 255, 256, UINT64_MAX,
                storage[align], storage[align + n / 2], storage[align + (n ? n - 1 : 0)]
            };
            for (uint64_t begin = 0; begin <= n + 2; begin++) {
                for (size_t k = 0; k < sizeof(needles) / sizeof(*needles); k++) {
                    uint64_t expected = n, got = UINT64_MAX;
                    uint64_t needle = needles[k], start = begin;
                    for (uint64_t i = begin; i < n; i++) {
                        if (view.data[i] == needle) {
                            expected = i;
                            break;
                        }
                    }
                    if (!vv_local_19_vive_play_cli_codec_p_4(view, &start, &needle, &got) || got != expected)
                        return 1;
                    count++;
                }
            }
        }
    }
    printf("%u complete searches\n", count);
    return 0;
}
