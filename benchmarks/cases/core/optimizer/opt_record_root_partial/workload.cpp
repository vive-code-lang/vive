#include "record_workload.hpp"

namespace bench {
Sample exercise(void *symbol, const Settings &settings) {
    return records::run<records::Result::cursor>(symbol, settings);
}
}
