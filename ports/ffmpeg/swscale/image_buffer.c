#include "image_buffer.h"
#include "image.h"
#include <stdlib.h>
#include <string.h>

static const char *const formats[] = {
    [VIVE_SWS_MONOW] = "monow", [VIVE_SWS_MONOB] = "monob",
    [VIVE_SWS_GRAY] = "gray", [VIVE_SWS_GRAY16BE] = "gray16be",
    [VIVE_SWS_RGB24] = "rgb24", [VIVE_SWS_RGB48BE] = "rgb48be",
    [VIVE_SWS_RGBA] = "rgba", [VIVE_SWS_YA8] = "ya8", [VIVE_SWS_YA16BE] = "ya16be"
};

static unsigned format_id(const char *name) {
    unsigned i = 0;
    while (i < sizeof formats / sizeof *formats && strcmp(name, formats[i])) ++i;
    return i;
}

bool vive_reformat_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                         const char *source_format, const char *requested_format) {
    if (!requested_format || !strcmp(source_format, requested_format)) return true;
    unsigned from = format_id(source_format), to = format_id(requested_format);
    uint64_t input_row, output_row, written;
    if ((from != VIVE_SWS_RGBA && to != VIVE_SWS_RGBA) ||
        !vive_sws_row_bytes(from, width, &input_row) ||
        !vive_sws_row_bytes(to, width, &output_row) || !height || height > SIZE_MAX / output_row)
        return false;
    size_t capacity = height * output_row;
    uint8_t *converted = malloc(capacity);
    if (!converted) return false;
    if (!vive_sws_image(*data, *size, converted, capacity, from, to, width, height,
                        input_row, output_row, &written) || written != capacity) {
        free(converted);
        return false;
    }
    free(*data);
    *data = converted;
    *size = written;
    return true;
}
