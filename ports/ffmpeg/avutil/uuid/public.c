/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/uuid.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char spelling[] = "01234567-89AB-cdEF-0123-456789aBCdef";
static unsigned cases;

static void record(int status, const uint8_t *bytes, size_t size)
{
    int32_t result = status;
    fwrite(&result, sizeof(result), 1, stdout);
    fwrite(bytes, size, 1, stdout);
    cases++;
}

static void parse(int form, int delta, int mutation, uint8_t replacement, int length)
{
    uint8_t bytes[128];
    char *src = (char *)bytes + 40;
    uint8_t *dst = (uint8_t *)src + delta;
    char *uuid = src;
    memset(bytes, 0xa5, sizeof(bytes));
    if (form == 2) {
        memcpy(src, "uRn:UuID:", 9);
        uuid += 9;
    }
    memcpy(uuid, spelling, sizeof(spelling));
    if (mutation >= 0) uuid[mutation] = (char)replacement;
    if (mutation < -1) src[-2 - mutation] = (char)replacement;
    if (length > 36) memset(uuid + 36, 'f', (size_t)(length - 36));
    if (length >= 0) uuid[length] = '\0';
    int result;
    if (form == 0) result = av_uuid_parse(src, dst);
    else if (form == 1) result = av_uuid_parse_range(src, src+(length<0 ? 36 : length), dst);
    else result = av_uuid_urn_parse(src, dst);
    record(result, bytes, sizeof(bytes));
}

static void format(int delta, unsigned seed)
{
    uint8_t bytes[128];
    uint8_t *uuid = bytes + 47;
    char *dst = (char *)uuid + delta;
    memset(bytes, 0x5a, sizeof(bytes));
    for (unsigned i = 0; i < AV_UUID_LEN; i++) {
        seed = seed * 1664525u + 1013904223u;
        uuid[i] = seed >> 24;
    }
    av_uuid_unparse(uuid, dst);
    record(0, bytes, sizeof(bytes));
}

int main(void)
{
    const uint8_t edits[] = {0, 'G', 0x80, '/'};
    for (int form = 0; form < 3; form++) {
        for (int delta = -16; delta <= 46; delta += 3) {
            parse(form,delta,-1,0,-1);
            for (int pos = 0; pos < 36; pos++)
                for (unsigned e = 0; e < sizeof(edits); e++)
                    parse(form,delta,pos,edits[e],-1);
            for (int length = 0; length <= 38; length++)
                parse(form,delta,-1,0,length);
            if (form == 2)
                for (int pos = 0; pos < 9; pos++)
                    parse(form,delta,-2-pos,0x1a,-1);
        }
    }
    char bounded[36];
    uint8_t decoded[AV_UUID_LEN];
    memcpy(bounded, spelling, sizeof(bounded));
    record(av_uuid_parse_range(bounded, bounded + sizeof(bounded), decoded), decoded, sizeof(decoded));
    uint8_t reversed[64] = {0};
    record(av_uuid_parse_range((const char *)reversed+1, (const char *)reversed, reversed+32), reversed, sizeof(reversed));
    for (int delta = -37; delta <= 16; delta++)
        for (unsigned seed = 0; seed < 17; seed++)
            format(delta,seed);
    fprintf(stderr,"%u UUID storage histories\n",cases);
    return ferror(stdout) ? 1 : 0;
}
