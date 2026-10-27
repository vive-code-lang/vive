#include "wav_stream.h"
#include "media.h"
#include "flac_output.h"
#include <assert.h>
#include <string.h>

bool write_bytes(FILE *f, const void *src, size_t size) { return fwrite(src, 1, size, f) == size; }
unsigned wav_source_format(unsigned tag, unsigned channels, unsigned align) {
    return tag == PCM ? (align / channels) * 8 : 0;
}
bool audio_gain_block(FILE *f, unsigned source, unsigned dst, const uint8_t *pcm, size_t n, unsigned gain) {
    assert(gain == VOLUME_UNITY);
    uint8_t out[32768];
    uint64_t wrote;
    return vive_wav_pcm_convert(pcm, n, out, sizeof(out), source, dst, &wrote) &&
           write_bytes(f, out, (size_t)wrote);
}
bool flac_output(FILE *a, FILE *b, unsigned format, unsigned ch, unsigned hz, uint64_t mask, const uint64_t *limit) {
    return false;
}
bool wave_tags_collect(struct WaveTags *tags, const uint8_t *src, size_t size, uint64_t begin, uint64_t end) {
    assert(0); return false;
}
bool audio_ima_packets(FILE *f, unsigned to, const uint8_t *src, size_t n, uint32_t align, unsigned ch) {
    return false;
}
int main(int argc, char **argv) {
    assert(argc == 2);
    struct WaveStreamInfo info;
    struct WaveSink sink = { .file=stdout, .codec=32, .gain=VOLUME_UNITY };
    return (strcmp(argv[1], "strict") == 0
            ? wav_strict_stream_audio(stdin, stdout, 32, &info)
            : wav_stream_audio(stdin, &sink, &info)) ? 0 : 1;
}
