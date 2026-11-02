#include <assert.h>
#include <pthread.h>

int __real_main(int argc, char **argv);
int __real_pthread_join(pthread_t thread, void **result);
static unsigned joined;

int __wrap_pthread_join(pthread_t thread, void **result) {
    int status = __real_pthread_join(thread, result);
    if (status == 0) ++joined;
    return status;
}

int __wrap_main(int argc, char **argv) {
    int status = __real_main(argc, argv);
    assert(joined == 1);
    return status;
}
