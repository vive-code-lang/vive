// Two production entry points. Link the before and after objects into one process.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t Word;
typedef bool Header(const uint8_t *, size_t, Word, Word, Word *, Word *, Word *, Word *);
typedef bool Inspect(uint8_t *, size_t, uint8_t *, size_t, Word, Word, Word, Word, Word, Word, Word *);
extern Header vive_before_header, vive_after_header;
extern Inspect vive_before_field, vive_after_field;

static Word allocations;
void *count_malloc(size_t size) { ++allocations; return malloc(size); }
void *count_calloc(size_t n, size_t size) { ++allocations; return calloc(n, size); }
void *count_realloc(void *p, size_t size) { ++allocations; return realloc(p, size); }

static Word headers(Header *read, unsigned calls, unsigned declared) {
    uint8_t header[24] = {0,0,'O','p','u','s','H','e','a','d',1,2,0x38,1,0x80,0xbb,0,0,0,0,0};
    Word total = 0;
    for (unsigned i = 0; i < calls; ++i) {
        Word out[4] = {42, 42, 42, 42};
        header[11] = (i & 1) + 1;
        bool full = declared ? declared == 19 : i % 7 != 0;
        bool ok = read(header, sizeof header, 2, full ? 19 : 18, out, out + 1, out + 2, out + 3);
        if (ok != full || out[0] != (full ? header[11] : 42) || out[1] != (full ? 312 : 42) ||
            out[2] != (full ? 48000 : 42) || out[3] != (full ? 0 : 42)) abort();
        total += out[0] + out[1] + out[2] + out[3];
    }
    return total;
}

static Word fields(Inspect *inspect, unsigned calls) {
    static const uint8_t sample[] = {'7',0xc3,0xa9,0xe4,0xb8,0xad,0xf0,0x9f,0x99,0x82};
    Word total = 0;
    for (unsigned i = 0; i < calls; ++i) {
        uint8_t input[sizeof sample], scratch[sizeof sample - 1] = {0};
        memcpy(input, sample, sizeof input);
        unsigned byte = i % sizeof scratch;
        Word value = UINT64_MAX;
        bool ok = inspect(input, sizeof input, scratch, sizeof scratch, 7, sizeof scratch, 1, 2, 4, byte, &value);
        if (!ok || value != sample[byte + 1]) abort();
        total += value;
    }
    return total;
}

static Word now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (Word)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    unsigned rounds = argc == 2 ? (unsigned)strtoul(argv[1], NULL, 10) : 18;
    Header *read[] = {vive_before_header, vive_after_header};
    Inspect *inspect[] = {vive_before_field, vive_after_field};
    puts("case,round,arm,calls,ns,allocations,checksum");
    for (unsigned round = 0; round < rounds; ++round) {
        for (unsigned j = 0; j < 2; ++j) {
            unsigned arm = (round + j) % 2;
            const char *label = arm ? "after" : "before";
            static const unsigned sizes[] = {19, 18, 0};
            static const char *names[] = {"opus-valid", "opus-short", "opus-mixed"};
            Word begin, sum, elapsed;
            for (unsigned i = 0; i < 3; ++i) {
                allocations = 0;
                begin = now();
                sum = headers(read[arm], 500000, sizes[i]);
                elapsed = now() - begin;
                printf("%s,%u,%s,500000,%llu,%llu,%llu\n", names[i], round, label,
                       (unsigned long long)elapsed, (unsigned long long)allocations, (unsigned long long)sum);
            }
            allocations = 0;
            begin = now();
            sum = fields(inspect[arm], 8000);
            elapsed = now() - begin;
            printf("fields,%u,%s,8000,%llu,%llu,%llu\n", round, label,
                   (unsigned long long)elapsed, (unsigned long long)allocations, (unsigned long long)sum);
        }
    }
}
