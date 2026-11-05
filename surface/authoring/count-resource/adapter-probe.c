/* Direct raw-leaf probe: no Source/Core compiler or client policy. */
#include <stdbool.h>
#include <stdint.h>

extern bool vloop_open(uint64_t *, uint64_t *);
extern bool vloop_close(uint64_t, uint64_t *);

bool vive_loop(uint64_t unused0, uint64_t unused1, uint64_t unused2,
               uint64_t *tag, uint64_t *payload, uint64_t *zero) {
    (void)unused0;
    (void)unused1;
    (void)unused2;
    uint64_t handle, data;
    if (!vloop_open(&handle, &data)) {
        *tag = 4;
    } else {
        *tag = vloop_close(handle, &data) ? 0 : 2;
    }
    *payload = data;
    *zero = 0;
    return true;
}
