#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Bitmask helpers for Z_p (p <= 61)
static inline uint64_t rotl_p(uint64_t m, int s, int p, uint64_t full) {
    s %= p; if (s < 0) s += p;
    if (s == 0) return m;
    return ((m << s) | (m >> (p - s))) & full;
}

static inline uint64_t rotr_p(uint64_t m, int s, int p, uint64_t full) {
    s %= p; if (s < 0) s += p;
    if (s == 0) return m;
    return ((m >> s) | (m << (p - s))) & full;
}

// Compute A + B and A \rplus B
static inline uint64_t sumset(uint64_t A, uint64_t B, int p, uint64_t full) {
    uint64_t res = 0;
    for (uint64_t tmp = B; tmp; tmp &= tmp - 1) {
        int b = __builtin_ctzll(tmp);
        res |= rotl_p(A, b, p, full);
    }
    return res;
}

static inline uint64_t rsumset(uint64_t A, uint64_t B, int p, uint64_t full) {
    uint64_t res = 0;
    for (uint64_t tmp = B; tmp; tmp &= tmp - 1) {
        int b = __builtin_ctzll(tmp);
        uint64_t Ab = A & ~(1ULL << b);
        res |= rotl_p(Ab, b, p, full);
    }
    return res;
}

static inline bool is_ap(uint64_t S, int p, uint64_t full) {
    int sz = __builtin_popcountll(S);
    if (sz <= 2 || sz >= p - 1) return true;
    // S is an AP with step d iff |S \cap (S + d)| == sz - 1
    for (int d = 1; d <= p / 2; d++) {
        uint64_t Sd = rotl_p(S, d, p, full);
        if (__builtin_popcountll(S & Sd) == sz - 1) return true;
    }
    return false;
}

void print_set(uint64_t S) {
    cout << "{";
    bool first = true;
    for (uint64_t t = S; t; t &= t - 1) {
        if (!first) cout << ",";
        cout << __builtin_ctzll(t);
        first = false;
    }
    cout << "}";
}

// Given B (bitmask), M (forbidden restricted sums), compute A_max(B, M):
// a in A_max iff for every b in B, either a == b or (a + b) mod p not in M
static inline uint64_t compute_Amax(uint64_t B, uint64_t M, int p, uint64_t full) {
    uint64_t forb = 0;
    for (uint64_t tmp = B; tmp; tmp &= tmp - 1) {
        int b = __builtin_ctzll(tmp);
        uint64_t shifted = rotr_p(M, b, p, full); // elements x with x + b in M
        shifted &= ~(1ULL << b); // a == b is allowed!
        forb |= shifted;
    }
    return full ^ forb;
}

// Mask of elements forbidden in A by adding a single element x to M (given B):
// a is forbidden iff a != x - b for... wait: a + b == x and a != b => a = (x - b) mod p, provided (x - b) != b (i.e. 2b != x)
static inline uint64_t forb_from_x(int x, uint64_t B, int p) {
    uint64_t f = 0;
    for (uint64_t tmp = B; tmp; tmp &= tmp - 1) {
        int b = __builtin_ctzll(tmp);
        int a = (x - b) % p; if (a < 0) a += p;
        if (a != b) f |= (1ULL << a);
    }
    return f;
}

// Check if there exists a subset A of Amax of size k with |A + B| >= k + l (non-arithmetic!)
// Wait: since |A \rplus B| <= p - |M| = k + l - 2, ANY k-subset A of Amax is ALREADY critical!
// And by Theorem thm:LQ(ii), if B is NOT an AP, then ANY critical pair (A, B) is AUTOMATICALLY a counterexample!
// WAIT A SECOND! CHECK THAT!
// Theorem thm:LQ(ii): if B is an AP, A is an AP. Conversely, if (A, B) is arithmetic, B IS an AP!
// So if B is NOT an AP and |Amax| >= k, then ANY k-subset A of Amax gives |A \rplus B| = k + l - 2 with B NOT an AP -> COUNTEREXAMPLE!!
// Wait: make sure k != l (we have k >= l + 3) and |A \rplus B| == k + l - 2 (automatic since <= p - |M| = k+l-2 and >= min(p, k+l-2) = k+l-2!).

// Search all non-AP B of size l (with 0, 1 in B? Wait: B might NOT have 0,1 in E, only 2 elements of E!
// If |E| >= 2, we can affinely map TWO elements of E to {0, 1}, so 0, 1 in E <= B!
// That covers 100% of ALL counterexamples up to affine equivalence!)
void search_prime(int p, int max_l_override = -1, bool only_top_band = false) {
    uint64_t full = (1ULL << p) - 1;
    // Generate all non-AP B of size l with 0, 1 in B, and 0, 1 in E (so 0, 2 in M)!
    // Wait: if 0, 1 in E, then 0, 1 in A AND 0, 2 in M!
    // Check: 0 in E => 2*0 = 0 in M, 0 in A; 1 in E => 2*1 = 2 in M, 1 in A!
    int max_l = (p - 2) / 3; // since k >= l+3 and k+2l <= p+1 => 3l + 3 <= p + 1 => 3l <= p - 2
    if (max_l_override > 0) max_l = min(max_l, max_l_override);

    cout << "\n=== Searching p=" << p << " (max_l=" << max_l << ", top_band_only=" << only_top_band << ") ===" << endl;

    atomic<bool> found(false);

    for (int l = 3; l <= max_l && !found.load(); l++) {
        // Generate all subsets B of size l containing {0, 1}
        vector<uint64_t> Bs;
        auto genB = [&](auto&& self, int start, int rem, uint64_t cur) -> void {
            if (rem == 0) {
                if (!is_ap(cur, p, full)) Bs.push_back(cur);
                return;
            }
            for (int x = start; x <= p - rem; x++) {
                self(self, x + 1, rem - 1, cur | (1ULL << x));
            }
        };
        genB(genB, 2, l - 2, 3ULL);

        int k_min = l + 3;
        int k_max = p + 1 - 2 * l;
        if (only_top_band) k_min = k_max; // k + 2l = p + 1

        cout << "  p=" << p << ", l=" << l << ", k in [" << k_min << ".." << k_max << "], non-AP B count=" << Bs.size() << endl;

        #pragma omp parallel for schedule(dynamic, 4)
        for (size_t bi = 0; bi < Bs.size(); bi++) {
            if (found.load()) continue;
            uint64_t B = Bs[bi];

            if (only_top_band) {
                // Theorem thm:pm1: |A+B| = p - 1 forces k = p + 1 - 2l, B <= A, 2B <= M, and |M| = l + 1!
                // First check B is 3-AP-free and compute A0 = Amax(B, 2B)
                uint64_t twoB = 0;
                for (uint64_t t = B; t; t &= t - 1) {
                    int b = __builtin_ctzll(t);
                    twoB |= (1ULL << ((2 * b) % p));
                }
                uint64_t A0 = compute_Amax(B, twoB, p, full);
                if ((A0 & B) != B) continue; // B must be subset of A!
                if (__builtin_popcountll(A0) < k_max) continue;
                // Now try adding 1 extra element z in Z_p \ 2B to M!
                for (int z = 0; z < p; z++) {
                    if (twoB & (1ULL << z)) continue;
                    uint64_t A1 = A0 & ~forb_from_x(z, B, p);
                    if ((A1 & B) == B && __builtin_popcountll(A1) >= k_max) {
                        // Pick k_max-subset containing B!
                        uint64_t A = B;
                        uint64_t rem = A1 & ~B;
                        while (__builtin_popcountll(A) < k_max) {
                            uint64_t lsb = rem & -rem;
                            A |= lsb; rem ^= lsb;
                        }
                        uint64_t rs = rsumset(A, B, p, full);
                        uint64_t os = sumset(A, B, p, full);
                        if (__builtin_popcountll(rs) == k_max + l - 2) {
                            #pragma omp critical
                            {
                                if (!found.exchange(true)) {
                                    cout << "\n!!! COUNTEREXAMPLE TO CONJECTURE conj:B FOUND (TOP BAND) !!!" << endl;
                                    cout << "p=" << p << " k=" << k_max << " l=" << l << " (k+2l=" << k_max+2*l << " <= p+1=" << p+1 << ")" << endl;
                                    cout << "A="; print_set(A); cout << "\nB="; print_set(B); cout << endl;
                                    cout << "|A rplus B|=" << __builtin_popcountll(rs) << " |A+B|=" << __builtin_popcountll(os) << endl;
                                }
                            }
                        }
                    }
                }
                continue;
            }

            // General band: 0, 1 in E => 0, 1 in A and 0, 2 in M!
            // Precompute forb[x] for each x in [0..p-1]
            uint64_t forb_x[64];
            for (int x = 0; x < p; x++) forb_x[x] = forb_from_x(x, B, p);

            uint64_t A_init = full & ~(forb_x[0] | forb_x[2]);
            // Must have 0, 1 in A_init (since 0, 1 in E)
            if ((A_init & 3ULL) != 3ULL) continue;

            // Candidates for remaining elements of M (other than 0 and 2)
            // Note: we cannot pick x if forb_x[x] kills 0 or 1!
            int cands[64], nc = 0;
            for (int x = 1; x < p; x++) {
                if (x == 2) continue;
                if (forb_x[x] & 3ULL) continue; // would forbid 0 or 1 from A!
                cands[nc++] = x;
            }

            // We need to find M containing {0, 2} of size m = p - k - l + 2 such that |Amax(B, M)| >= k!
            // Equivalently: for ANY M of size m >= 2 containing {0, 2}, let k_eff = |Amax(B, M)|.
            // If k_eff >= p - m - l + 2, AND k_eff >= l + 3 (Wait: we can take any k in [l+3 .. min(k_eff, p+1-2l)] with k = p - m - l + 2!)
            // Wait: m = p - k - l + 2 => k = p - m - l + 2!
            // For k in [k_min .. k_max], m is in [m_min .. m_max] where:
            //   m_min = p - k_max - l + 2 = l + 1
            //   m_max = p - k_min - l + 2 = p - 2l - 1
            int m_min = p - k_max - l + 2; // = l + 1
            int m_max = p - k_min - l + 2; // = p - 2l - 1

            // DFS choosing elements of M from cands!
            // At step depth (current |M| = depth), we have A_cur.
            // To EVER succeed at some m >= max(depth, m_min), we need |A_cur| >= p - m_max - l + 2 = k_min!
            // Even tighter: at depth, if depth >= m_min, check if |A_cur| >= p - depth - l + 2!
            auto dfsM = [&](auto&& self, int idx, int m_cur, uint64_t A_cur) -> void {
                if (found.load()) return;
                int szA = __builtin_popcountll(A_cur);
                if (szA < k_min) return;
                if (m_cur >= m_min) {
                    int k_need = p - m_cur - l + 2;
                    if (szA >= k_need && k_need >= k_min && k_need <= k_max) {
                        // FOUND!! Build A of size k_need containing {0, 1}
                        uint64_t A = 3ULL;
                        uint64_t rem = A_cur & ~3ULL;
                        while (__builtin_popcountll(A) < k_need) {
                            uint64_t lsb = rem & -rem;
                            A |= lsb; rem ^= lsb;
                        }
                        uint64_t rs = rsumset(A, B, p, full);
                        uint64_t os = sumset(A, B, p, full);
                        if (__builtin_popcountll(rs) == k_need + l - 2 && !is_ap(B, p, full)) {
                            #pragma omp critical
                            {
                                if (!found.exchange(true)) {
                                    cout << "\n!!! COUNTEREXAMPLE TO CONJECTURE conj:B FOUND !!!" << endl;
                                    cout << "p=" << p << " k=" << k_need << " l=" << l << " (k+2l=" << k_need+2*l << " <= p+1=" << p+1 << ")" << endl;
                                    cout << "A="; print_set(A); cout << "\nB="; print_set(B); cout << endl;
                                    cout << "|A rplus B|=" << __builtin_popcountll(rs) << " |A+B|=" << __builtin_popcountll(os) << endl;
                                }
                            }
                            return;
                        }
                    }
                }
                if (m_cur == m_max) return;
                // Need at least (m_min - m_cur) more elements if m_cur < m_min
                int need_more = max(1, m_min - m_cur);
                for (int i = idx; i <= nc - need_more; i++) {
                    uint64_t An = A_cur & ~forb_x[cands[i]];
                    if (__builtin_popcountll(An) >= k_min) {
                        self(self, i + 1, m_cur + 1, An);
                        if (found.load()) return;
                    }
                }
            };
            dfsM(dfsM, 0, 2, A_init);
        }
    }
    if (!found.load()) {
        cout << "  p=" << p << ": NO counterexample found." << endl;
    }
}

int main() {
    // Sanity check: reproduce Example ex:B at p=13 (k=7, l=4, k+2l=15=p+2)!
    {
        int p = 13; uint64_t full = (1ULL << p) - 1;
        uint64_t A = (1<<0)|(1<<1)|(1<<2)|(1<<3)|(1<<5)|(1<<6)|(1<<9);
        uint64_t B = (1<<0)|(1<<2)|(1<<5)|(1<<6);
        uint64_t rs = rsumset(A, B, p, full);
        uint64_t os = sumset(A, B, p, full);
        cout << "Sanity ex:B (p=13): |A rplus B|=" << __builtin_popcountll(rs)
             << " (expect 9), |A+B|=" << __builtin_popcountll(os)
             << " (expect 13), is_ap(B)=" << is_ap(B, p, full) << endl;
    }

    // Phase 1: EXHAUSTIVE full-band search for p = 17, 19, 23!
    search_prime(17, -1, false);
    search_prime(19, -1, false);
    search_prime(23, 5, false); // l=3,4,5 exhaustive for p=23

    // Phase 2: Top-band (|A+B| = p-1, k+2l = p+1) for p = 23, 29, 31!
    search_prime(23, -1, true);
    search_prime(29, 7, true);
    search_prime(31, 6, true);
    return 0;
}
