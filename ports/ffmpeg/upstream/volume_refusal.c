/* Link this probe in place of the Vive archive only in the negative control. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "volume_vive.h"

bool vive_volume_s16le(uint8_t *plane, size_t bytes, uint64_t gain, uint64_t *out)
{
    static unsigned calls;
    const char *mode = getenv("VIVE_VOLUME_PROBE");
    unsigned selected = (unsigned)strtoul(getenv("VIVE_VOLUME_PLANE"), NULL, 10);
    if (++calls != selected) {
        *out = bytes;
        return true;
    }
    fprintf(stderr, "Vive volume probe %s call %u gain %llu\n", mode, calls,
            (unsigned long long)gain);
    if (strcmp(mode, "short"))
        return false;
    *out = bytes - 1;
    return true;
}
