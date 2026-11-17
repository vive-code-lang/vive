/* SPDX-License-Identifier: MIT */
#include "vive_scan.h"
#include VIVE_SCAN_POLICY
#include "numeric_libm.h"

typedef struct FFViveScan {
    const unsigned char *input, *format;
    va_list args;
} FFViveScan;

bool ff_vive_scan_format_byte(uint64_t context, uint64_t pos, uint64_t *byte)
{
    *byte = ((FFViveScan *)(uintptr_t)context)->format[pos];
    return true;
}
bool ff_vive_scan_input_byte(uint64_t context, uint64_t pos, uint64_t *byte)
{
    *byte = ((FFViveScan *)(uintptr_t)context)->input[pos];
    return true;
}
static size_t ff_scan_window(const uint8_t *text)
{
    /* ffstring_read supplies one character and borrows up to 256 more. */
    const unsigned char *nul = memchr(text, 0, 257);
    return nul ? (size_t)(nul - text) : 257;
}
bool ff_vive_scan_window(uint64_t context, uint64_t pos, uint64_t *count)
{
    *count = ff_scan_window(((FFViveScan *)(uintptr_t)context)->input + pos);
    return true;
}
bool ff_vive_scan_argument(uint64_t context, uint64_t mode, uint64_t ordinal, uint64_t *dest)
{
    FFViveScan *s = (void *)(uintptr_t)context;
    if (mode == 0) {
        *dest = (uintptr_t)va_arg(s->args, void *);
    } else {
        va_list copy;
        va_copy(copy, s->args);
        for (uint64_t i = 1; i < ordinal; i++)
            va_arg(copy, void *);
        *dest = (uintptr_t)va_arg(copy, void *);
        va_end(copy);
    }
    return true;
}
bool ff_vive_scan_put_byte(uint64_t address, uint64_t pos, uint64_t byte)
{
    ((unsigned char *)(uintptr_t)address)[pos] = (unsigned char)byte;
    return true;
}
bool ff_vive_scan_put_integer(uint64_t address, uint64_t size, uint64_t bits)
{
    void *dst = (void *)(uintptr_t)address;
    switch ((int64_t)size) {
    case -2: *(char *)dst = (char)bits; break;
    case -1: *(short *)dst = (short)bits; break;
    case  0: *(int *)dst = (int)bits; break;
    case  1: *(long *)dst = (long)bits; break;
    case  3: *(long long *)dst = (long long)bits; break;
    }
    return true;
}
bool ff_vive_scan_put_pointer(uint64_t address, uint64_t bits)
{
    *(void **)(uintptr_t)address = (void *)(uintptr_t)bits;
    return true;
}
bool ff_vive_scan_put_float(uint64_t address, uint64_t width, uint64_t bits)
{
    if (width == sizeof(uint32_t)) {
        uint32_t narrow = (uint32_t)bits;
        memcpy((void *)(uintptr_t)address, &narrow, sizeof(narrow));
    } else {
        memcpy((void *)(uintptr_t)address, &bits, sizeof(bits));
    }
    return true;
}

/* Numerical conversions begin in the current FFmpeg input window. Only a
 * request past its end may examine more caller memory. */
typedef struct FFViveNumberInput {
    const uint8_t *text;
    size_t end, width;
} FFViveNumberInput;

bool ff_vive_scan_tail_byte(uint64_t stream, uint64_t at, uint64_t *byte)
{
    FFViveNumberInput *input = (void *)(uintptr_t)stream;
    if (input->width && at >= input->width) {
        *byte = 256;
        return true;
    }
    while (at >= input->end) {
        size_t size = ff_scan_window(input->text + input->end);
        input->end += size;
        if (!size) {
            *byte = 256;
            return true;
        }
    }
    *byte = input->text[at];
    return true;
}

bool ff_vive_scan_number(uint64_t context, uint64_t pos, uint64_t buffered, uint64_t width,
                         uint64_t base, uint64_t precision, uint64_t floating,
                         uint64_t *used, uint64_t *bits, uint64_t *effect, uint64_t *window)
{
    FFViveScan *s = (void *)(uintptr_t)context;
    FFViveNumberInput input = {s->input + pos, (size_t)(buffered - pos), (size_t)width};
    size_t span = width && width < input.end ? (size_t)width : input.end;
    bool ok;
    if (floating) {
        uint32_t limbs[128];
        ok = vive_ff_scan_float(input.text, span, (uintptr_t)&input, precision,
                                (uint8_t *)limbs, sizeof(limbs), used, bits, effect);
    } else {
        ok = vive_ff_scan_integer(input.text, span, (uintptr_t)&input, base, used, bits, effect);
    }
    *window = pos + input.end;
    return ok;
}
bool ff_vive_scan_errno(uint64_t error)
{
    errno = (int)error;
    return true;
}
int av_sscanf(const char *string, const char *format, ...)
{
    FFViveScan s = {.input = (const unsigned char *)string, .format = (const unsigned char *)format};
    uint8_t set[32];
    uint64_t matches;
    va_start(s.args, format);
    bool ok = vive_ff_av_scan((uintptr_t)&s, set, sizeof(set), EINVAL, ERANGE, &matches);
    va_end(s.args);
    return ok ? (int)(int64_t)matches : EOF;
}
