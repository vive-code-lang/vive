#include "client.h"

static int controls(void) {
    uint8_t bad[] = {0xa1, 0x82, 0, 0x32, 0x80, 0xb2};
    struct vive_header_result h = vive_header(bad + 1, 2);
    struct vive_window_result w = vive_window(bad, sizeof bad, 3, 5);
    if (!h.ok || h.out_v0 != 0 || !w.ok || w.out_v0 != 0) return 1;
    if (vive_window(bad, sizeof bad, 5, 4).ok || vive_window(bad, sizeof bad, 0, 7).ok) return 1;
    return memcmp(bad, (uint8_t[]){0xa1,0x82,0,0x32,0x80,0xb2}, sizeof bad) != 0;
}

static uint64_t work(Input data, int window) {
    uint64_t digest = UINT64_C(1469598103934665603);
    for (size_t frame = 0; frame < data.length;) {
        uint32_t length;
        memcpy(&length, data.data + frame, sizeof length);
        frame += sizeof length;
        size_t end = frame + length;
        for (size_t i=frame; i<end;) {
            uint64_t span, payload, kind;
            if (window) {
                struct vive_window_result h = vive_window(data.data, data.length, i, end);
                if (!h.ok || h.out_v0 != 1) exit(1);
                span = h.out_v1; payload = h.out_v2; kind = h.out_v3;
            } else {
                struct vive_header_result h = vive_header(data.data + i, end - i);
                if (!h.ok || h.out_v0 != 1) exit(1);
                span = h.out_v1; payload = h.out_v2; kind = h.out_v3;
            }
            if (!span || span > end - i) exit(1);
            digest = mix(mix(mix(digest, span), payload), kind);
            i += span;
        }
        frame = end;
    }
    return digest;
}
