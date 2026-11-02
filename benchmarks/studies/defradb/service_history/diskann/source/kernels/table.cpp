#include <algorithm>
#include <cstddef>

extern "C" void cpp_matrix(const float *point, const float *matrix, float *out,
                           std::size_t width, std::size_t rows) {
    for (std::size_t r=0; r<rows; ++r) {
        double sum=0;
        for (std::size_t i=0; i<width; ++i) {
            double delta=static_cast<double>(point[i])-static_cast<double>(matrix[r*width+i]);
            sum+=delta*delta;
        }
        out[r]=static_cast<float>(sum);
    }
}
