#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

int main() {
    std::ios::sync_with_stdio(false);
    constexpr int bins = 6, paths = 252, states = bins * paths;
    using Integer = std::int64_t;
    std::vector<Integer> edge(bins * states * states), local(states * bins * bins);
    for (auto* table : {&edge, &local}) {
        std::cin.read(reinterpret_cast<char*>(table->data()), sizeof(Integer) * table->size());
        if (!std::cin) return 2;
    }
    if (std::cin.peek() != std::char_traits<char>::eof()) return 3;

    // The indices agree with lexicographic order of the five horizontal-step positions.
    std::array<std::vector<int>, bins * bins> through;
    std::array<int, 2 * (bins - 1)> steps{};
    std::fill_n(steps.begin(), bins - 1, 1);
    int index = 0;
    do {
        int x = 0, y = 0;
        through[0].push_back(index);
        for (int right : steps) {
            x += right;
            y += 1 - right;
            through[bins * x + y].push_back(index);
        }
        ++index;
    } while (std::prev_permutation(steps.begin(), steps.end()));
    if (index != paths) return 4;

    Integer minimum = std::numeric_limits<Integer>::max();
    Integer count = 0;
    for (int x = 0; x < bins; ++x) {
        for (int y = 0; y < bins; ++y) {
            for (int z = 0; z < bins; ++z) {
                const int yz = y*bins+z, zx = z*bins+x, xy = x*bins+y;
                for (int i : through[yz]) {
                    const int a = x*paths+i;
                    const Integer first = local[a*bins*bins+yz];
                    for (int j : through[zx]) {
                        const int b = y*paths+j;
                        const Integer pair = first + edge[(z*states+a)*states+b] + local[b*bins*bins+zx];
                        for (int k : through[xy]) {
                            const int c = z*paths+k;
                            const Integer score = pair + edge[(x*states+b)*states+c]
                                                      + edge[(y*states+c)*states+a]
                                                      + local[c*bins*bins+xy];
                            minimum = std::min(minimum, score);
                            ++count;
                        }
                    }
                }
            }
        }
    }
    std::cout << minimum << ' ' << count << '\n';
}
