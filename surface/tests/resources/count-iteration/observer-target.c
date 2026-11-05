/* Independent C target stubs; these are not generated Surface/Core clients. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

extern bool vloop_open(uint64_t *, uint64_t *);
extern bool vloop_read(uint64_t, uint64_t *);
extern bool vloop_close(uint64_t, uint64_t *);
extern bool vexit_open(uint64_t *, uint64_t *);
extern bool vexit_read(uint64_t, uint64_t *);
extern bool vexit_close(uint64_t, uint64_t *);

#if defined(VIVE_OBSERVER_M1)
#define provider_open vexit_open
#define provider_read vexit_read
#define provider_close vexit_close
#else
#define provider_open vloop_open
#define provider_read vloop_read
#define provider_close vloop_close
#endif

static void publish(uint64_t *first, uint64_t *second, uint64_t *third,
                    uint64_t a, uint64_t b, uint64_t c) {
    *first = a;
    if (second) *second = b;
    if (third) *third = c;
}

static bool execute(uint64_t command, uint64_t *first,
                    uint64_t *second, uint64_t *third) {
    uint64_t handle = 81, data = 82;
    if (command == 1) {
        *first = 777;
        return false;
    }
    if (command == 13) {
        (void)provider_open(NULL, &data);
        abort();
    }
    if (command == 15) return false;
    if (command >= 2 && command <= 16) {
        bool opened = provider_open(&handle, &data);
        if (!opened) {
            publish(first, second, third, data, 0, 0);
            return true;
        }
        switch (command) {
        case 2:
            (void)provider_read(handle + 1, &data);
            abort();
        case 3:
            (void)provider_close(handle, &data);
            (void)provider_close(handle, &data);
            abort();
        case 4:
            (void)provider_open(&handle, &data);
            abort();
        case 5: {
            bool closed = provider_close(handle, &data);
            publish(first, second, third, data, closed, 0);
            return true;
        }
        case 6:
            publish(first, second, third, 61, 62, 63);
            return true; /* Deliberate leaked FILE, visible before observer cleanup. */
        case 7: {
            uint64_t a, b, c;
            (void)provider_read(handle, &a);
            (void)provider_read(handle, &b);
            (void)provider_read(handle, &c);
            (void)provider_close(handle, &data);
            publish(first, second, third, a, b, c);
            return true;
        }
        case 8:
            (void)provider_close(handle, &data);
            publish(first, second, third, data, 0, 0);
            return true;
        case 9: {
            uint64_t sum = 0, successes = 0;
            for (unsigned i = 0; i < 4; ++i) {
                if (provider_read(handle, &data)) { sum += data; ++successes; }
            }
            uint64_t last = data;
            (void)provider_close(handle, &data);
            publish(first, second, third, last, successes, sum);
            return true;
        }
        case 10:
            (void)provider_close(handle + 1, &data);
            abort();
        case 11:
            (void)provider_close(handle, &data);
            (void)provider_open(&handle, &data);
            abort();
        case 12:
            (void)provider_read(handle, NULL);
            abort();
        case 14:
            for (unsigned i = 0; i < 7; ++i)
                (void)provider_read(handle, &data);
            abort();
        case 16:
            (void)provider_close(handle, &data);
            return false;
        default:
            abort();
        }
    }
    publish(first, second, third, command, 33, 44);
    return true;
}

#if defined(VIVE_OBSERVER_REPORT)
bool vive_loop(uint64_t command, uint64_t b, uint64_t c,
               uint64_t *first, uint64_t *second, uint64_t *third) {
    if (b != 33 || c != 44) abort();
    return execute(command, first, second, third);
}
#elif defined(VIVE_OBSERVER_PREHEADER)
bool vive_loop(uint64_t command, uint64_t b, uint64_t c, uint64_t *first) {
    if (b != 33 || c != 44) abort();
    return execute(command, first, NULL, NULL);
}
#elif defined(VIVE_OBSERVER_M1)
bool vive_loop(uint64_t command, uint64_t *first) {
    return execute(command, first, NULL, NULL);
}
#endif
