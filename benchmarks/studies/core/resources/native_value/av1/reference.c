#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "libavutil/rational.h"
#include "libavcodec/av1_parse.h"

int reference_fields(const uint8_t *bytes, int length, uint64_t *fields)
{
    int start, kind, temporal, spatial;
    int64_t size;
    int total = parse_obu_header(bytes, length, &size, &start, &kind, &temporal, &spatial);
    if (total < 0)
        return total;
    fields[0] = total;
    fields[1] = start;
    fields[2] = size;
    fields[3] = kind;
    fields[4] = temporal;
    fields[5] = spatial;
    return total;
}

