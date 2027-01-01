/* Lower bound for min(0,inf f) for the piecewise polynomial entered.
 * Single-process private binary protocol, native signed 64-bit words.
 * There is no floating point operation. The caller accounts for errors
 * in the integer representation of input coefficients and weights. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { DEG = 19, N = DEG+1, BINS = 125, STEP = 32, GRID = BINS*STEP,
       MAXCOL = 512, MAXTERM = 2048 };
#define UNIT (INT64_C(1)<<60)
typedef int64_t word;
typedef __int128 wide;
typedef struct { word col, w, l, r; } Term;
typedef word Poly[N];
static Poly table[MAXCOL][BINS];
static Term terms[MAXTERM];
static unsigned long visits;

static void require(int ok) {
    if (!ok) {
        fputs("invalid Bernstein kernel input\n", stderr);
        exit(2);
    }
}
static word lesser(word a, word b) { return a < b ? a : b; }
static word greater(word a, word b) { return a > b ? a : b; }

/* These implement floor, including for negative odd numerators. */
static word half(word v) { return v/2 - (v < 0 && v%2 != 0); }
static word scaled(wide v) { return (word)(v/UNIT - (v < 0 && v%UNIT != 0)); }

/* Return a lower bound for min(cut, inf p) on [lo/32,hi/32].
 * Round every de Casteljau average down. Max depth and work affect
 * tightness only, since stopping always uses the coefficient minimum. */
static word lower(const word p[N], int lo, int hi, int depth, word cut) {
    word low = p[0];
    for (int j=1; j<N; ++j) low = lesser(low,p[j]);
    if (low >= cut) return cut;
    if (depth == 30 || ++visits > 200000 ||
        (lo == 0 && hi == STEP && lesser(p[0],p[DEG]) - low <= 64))
        return low;
    Poly left, right, row;
    for (int j=0; j<N; ++j) row[j]=p[j];
    left[0]=row[0];
    right[DEG]=row[DEG];
    for (int i=1; i<=DEG; ++i) {
        for (int j=0; j<=DEG-i; ++j) row[j]=half(row[j]+row[j+1]);
        left[i]=row[0];
        right[DEG-i]=row[DEG-i];
    }
    if (lo < STEP/2)
        cut = lower(left,2*lo,(int)lesser(STEP,2*hi),depth+1,cut);
    if (hi > STEP/2)
        cut = lower(right,(int)greater(0,2*lo-STEP),2*hi-STEP,depth+1,cut);
    return cut;
}

/* A basis column has absolute coefficients <= 3*2^60. The weights
 * have sum of absolute values <= 2^60. Accordingly every partial dot
 * product fits in signed 128 bits, and p[j], sums of two p[j] and
 * differences of two p[j] fit in signed 64 bits. */
static word solve(int n) {
    word bound=0;
    visits=0;
    for (int bin=0; bin<BINS; ++bin) {
        int base=bin*STEP;
        for (int x=base; x<base+STEP; ) {
            int end=base+STEP;
            wide a[N]={0};
            for (int i=0; i<n; ++i) {
                Term t=terms[i];
                if (t.r <= x) continue;
                if (t.l > x) {
                    end=(int)lesser(end,t.l);
                    continue;
                }
                end=(int)lesser(end,t.r);
                const word *col=table[t.col][bin];
                for (int j=0; j<N; ++j) a[j]+=(wide)t.w*col[j];
            }
            Poly p;
            for (int j=0; j<N; ++j) p[j]=scaled(a[j]);
            bound=lower(p,x-base,end-base,0,bound);
            x=end;
        }
    }
    return bound;
}

int main(void) {
    int cols=0;
    word n;
    while (fread(&n,sizeof(word),1,stdin)==1) {
        if (n == -1) return 0;
        if (!n) {
            require(cols<MAXCOL);
            require(fread(table[cols],sizeof(Poly),BINS,stdin)==BINS);
            for (int i=0; i<BINS; ++i)
                for (int j=0; j<N; ++j) {
                    word v=table[cols][i][j];
                    require(-3*UNIT<=v && v<=3*UNIT);
                }
            ++cols;
            continue;
        }
        require(0<n && n<=MAXTERM);
        wide norm=0;
        for (int i=0; i<n; ++i) {
            word w[4];
            require(fread(w,sizeof(word),4,stdin)==4);
            require(0<=w[0] && w[0]<cols && 0<=w[2] && w[2]<w[3] && w[3]<=GRID);
            norm+=w[1]>=0 ? w[1] : -(wide)w[1];
            terms[i]=(Term){w[0],w[1],w[2],w[3]};
        }
        require(norm<=UNIT);
        word value=solve((int)n);
        require(fwrite(&value,sizeof(word),1,stdout)==1);
        require(fflush(stdout)==0);
    }
    return 2;
}
