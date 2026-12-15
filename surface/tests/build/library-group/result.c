#include "vive_create.h"
#include "vive_read.h"

int main(void) {
    struct vive_create_result made = vive_create(77);
    if (!made.ok) return 1;
    struct vive_read_result read = vive_read(&made.out0);
    return !(read.ok && read.out0 == 77);
}
