/* SPDX-License-Identifier: MIT */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include "libavutil/avstring.h"
#include <errno.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>
#endif

typedef union Target {
    double d;
    int i;
    long long ll;
    long l;
    void *p;
    unsigned char bytes[96];
} Target;

static unsigned cases;
static void record(int result, int error, int flags, const void *data, size_t size)
{
    int32_t code[] = {result, error, flags};
    fwrite(code, sizeof(code), 1, stdout);
    fwrite(data, size, 1, stdout);
    cases++;
}

static void scan(const char *text, const char *format, int absent)
{
    Target target[9];
    memset(target, 0xa5, sizeof(target));
    errno = EDOM;
    feclearexcept(FE_ALL_EXCEPT);
    int result = av_sscanf(text, format, absent ? NULL : (void *)&target[0], (void *)&target[1],
                          (void *)&target[2], (void *)&target[3], (void *)&target[4],
                          (void *)&target[5], (void *)&target[6], (void *)&target[7],
                          (void *)&target[8]);
    int error = errno;
    record(result, error, fetestexcept(FE_ALL_EXCEPT), target, sizeof(target));
}

static void overlaps(void)
{
    static const char *inputs[] = {"0AbCdef", "123abc", "999xyzw"};
    static const char *formats[] = {"%3c%3c%n", "%3s%3[abcde]%n", "%hhd%4c%n", "%2u%3c%n"};
    for (unsigned i = 0; i < sizeof(inputs)/sizeof(*inputs); ++i) {
        for (unsigned j = 0; j < sizeof(formats)/sizeof(*formats); ++j) {
            for (int shift = -4; shift <= 7; ++shift) {
                union { max_align_t align; uint8_t bytes[96]; } storage;
                memset(storage.bytes, 0x45, sizeof(storage.bytes));
                unsigned char *text = storage.bytes + 16;
                memcpy(text, inputs[i], strlen(inputs[i]) + 1);
                /* Leave a second terminator when an aliased field replaces the first. */
                text[24] = 0;
                Target second, consumed;
                memset(&second, 0x67, sizeof(second));
                memset(&consumed, 0x76, sizeof(consumed));
                /* %u stores an int and therefore needs aligned storage. */
                if (j == 3 && ((uintptr_t)(text + shift) % _Alignof(unsigned))) continue;
                errno = EDOM; feclearexcept(FE_ALL_EXCEPT);
                int rc = av_sscanf((const char *)text, formats[j], text + shift, &second, &consumed);
                int saved = errno;
                record(rc, saved, fetestexcept(FE_ALL_EXCEPT), storage.bytes, sizeof(storage.bytes));
                fwrite(&second, sizeof(second), 1, stdout);
                fwrite(&consumed, sizeof(consumed), 1, stdout);
            }
        }
    }
    for (unsigned n = 255; n <= 259; n++) {
        char source[600], first[360], last[12], fmt[40];
        memset(source, 'A', sizeof(source)); source[555] = 0;
        memset(first, 0x22, sizeof(first)); memset(last, 0x33, sizeof(last));
        snprintf(fmt, sizeof(fmt), "%%%uc%%hhn%%5c", n);
        errno = EDOM; feclearexcept(FE_ALL_EXCEPT);
        int r = av_sscanf(source, fmt, first, source + 257, last);
        int saved = errno;
        record(r, saved, fetestexcept(FE_ALL_EXCEPT), last, sizeof(last));
        fwrite(source + 250, 1, 16, stdout);
    }
    for (unsigned length = 254; length <= 260; ++length) {
        char input[320], suffix[8] = {0};
        unsigned long long number = 0;
        int end = -999;
        memset(input, '7', length);
        memcpy(input + length, "uvwxyz", 7);
        errno = EDOM; feclearexcept(FE_ALL_EXCEPT);
        int rc = av_sscanf(input, "%llu%hhn%4c%n", &number,
                           (signed char *)input + 257, suffix, &end);
        int saved = errno;
        record(rc, saved, fetestexcept(FE_ALL_EXCEPT), suffix, sizeof(suffix));
        fwrite(&number, sizeof(number), 1, stdout);
        fwrite(&end, sizeof(end), 1, stdout);
        fwrite(input + 253, 1, 8, stdout);
    }
    char fmt[32] = "%3c%3c%n", input[] = "%nZabc";
    int n = 0x12345678, tail = 0x67894512;
    errno = EDOM; feclearexcept(FE_ALL_EXCEPT);
    int r = av_sscanf(input,fmt,fmt + 3,&n,&tail);
    int saved = errno;
    record(r,saved,fetestexcept(FE_ALL_EXCEPT),fmt,sizeof(fmt));
    fwrite(&n,sizeof(n),1,stdout);
}

static void numeric_windows(void)
{
    const unsigned lengths[] = {254, 256, 257, 513, 514, 1028};
    const char *prefixes[] = {"0.", "0x0.", "nan(", "1e-", "0x"};
    const char *tails[] = {"3812e-2!", "f3p+6!", ")!", "73!", "ff!"};
    for (unsigned i = 0; i < sizeof(lengths)/sizeof(*lengths); ++i) {
        for (unsigned j = 0; j < sizeof(tails)/sizeof(*tails); ++j) {
            char text[1100], format[40];
            unsigned n = lengths[i];
            size_t start = strlen(prefixes[j]);
            memcpy(text, prefixes[j], start);
            memset(text + start, j == 2 ? 'a' : '0', n);
            strcpy(text + start + n, tails[j]);
            const char *conversion = j == 4 ? "llx" : "lf";
            snprintf(format, sizeof(format), "%%%s%%n%%3c", conversion);
            scan(text, format, 0);
            snprintf(format, sizeof(format), "%%%u%s%%n%%3c", n + 1, conversion);
            scan(text, format, 0);
        }
    }
}

#if defined(__unix__) || defined(__APPLE__)
/* The input starts as a valid C string. The first conversion then overwrites
 * its terminator. The next conversion ends earlier, inside the input window
 * already exposed by FFmpeg. It must never read the protected page. */
static int guarded_aliases(void)
{
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    char *base = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (base == MAP_FAILED || mprotect(base + page, page, PROT_NONE)) return 1;
    const char *values[] = {"1x23", "1+2x", "1nanX", "1abc", "1inX", "1+!", "1.n"};
    const char *formats[] = {"%c%d", "%c%d", "%c%lf", "%c%lf", "%c%lf", "%c%d", "%c%lf"};
    for (unsigned i = 0; i < sizeof(values)/sizeof(*values); ++i) {
        size_t n = strlen(values[i]);
        char *input = base + page - 1 - n;
        memcpy(input, values[i], n + 1);
        Target value;
        memset(&value, 0x6b, sizeof(value));
        void *dst = strchr(formats[i], 'd') ? (void *)&value.i : (void *)&value.d;
        errno = EDOM; feclearexcept(FE_ALL_EXCEPT);
        int matches = av_sscanf(input, formats[i], input + n, dst);
        int saved = errno;
        record(matches, saved, fetestexcept(FE_ALL_EXCEPT), &value, sizeof(value));
    }
    return munmap(base, 2 * page);
}
#endif

int main(void)
{
    const char *inputs[] = {"", " ", "\t\n\v", "a", "abc", "Z", "%%", " \t%12", "12xy", " 08z",
        "12 34 56", "abcd xyz 19", "-0", "+0x0.0p0", "-0e600", "0x1.fffffep127", "3.4028234663852885981170418348451692544e38", "0x1f 77", "-01 +99", "0xg", "1e+", "0x1.fp-7!", "inf", "nan(x)", "INFINITY?",
        "-1.000000059604644775390625", "18446744073709551618", "1e-308", "z-a]-_", "aB\xff\x80"};
    const char *formats[] = {"", " ", "a", "a%n", "%%c", "%%%d%n", "%n", "%*n%d", "%c%n",
        "%3c%n", "%s%n", "%3s %3c%n", "%4[ab]%n", "%6[^a-z]%n", "%[-z-a]%n", "%[]a]%n",
        "%[a--z]%n", "%[^]]%n", "%[abc", "%[]", "%Q", "%lQ%c", "%1c%n%2c",
        "%d%n", "%hhd%n", "%hu%n", "%Ld%n", "%jd %lld%n", "%zu%hhn", "%p%n",
        "%1$d%1$n%3$d", "%*d%2$hhd%1$c", "%3$d%2$d%1$d%n", "%i%x%o", "%3$d%1$d%2$c", "%0$d%1$c", "%*2d%c%n", "%010u%n", "%2x%n",
        "%f%n", "%lf%n", "%La%n", "%hf%n", "%*e%c%n", "%G %d", "%4f%2c%n",
        "%ms%n", "%lc%n", "%S%n", "%m[abc]%n", "%3C%n"};
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned m = 0; m < sizeof(modes)/sizeof(*modes); m++) {
        if (fesetround(modes[m])) return 1;
        for (unsigned i = 0; i < sizeof(inputs)/sizeof(*inputs); ++i)
            for (unsigned j = 0; j < sizeof(formats)/sizeof(*formats); ++j) {
                scan(inputs[i], formats[j], 0);
                if (m == 0) scan(inputs[i], formats[j], 1);
            }
    }
    overlaps();
    numeric_windows();
#if defined(__unix__) || defined(__APPLE__)
    if (guarded_aliases()) return 1;
#endif
    fprintf(stderr, "%u scanf histories\n", cases);
    return ferror(stdout) ? 1 : 0;
}
