/* Check, at a fixed lower bound, a finite certificate of the form
 * Ruler170.Bernstein.Covered. The search uses a moving cutoff in
 * bernstein_min.c. This program never updates or searches for a bound.
 *
 * Build a single partition of [0,4000] from all endpoints. Each term
 * contributes to whole segments only. Accumulate by term, then test
 * all segments. No table of past minima or saved search tree is read.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { SIZE=4000, WIDTH=32, BINS=SIZE/WIDTH, K=20, LIMIT=2048, COLUMNS=512 };
typedef int64_t Z;
typedef __int128 Acc;
typedef Z Row[K];
static const Z u = INT64_C(1)<<60;
static Row data[COLUMNS][BINS];
static Acc sum[SIZE][K];
static int edge[SIZE+1], idx[SIZE+1];
static int loaded;
static Z visits, leaves, deepest;
static void check(int p) {
    if (!p) {
        fputs("malformed data in Bernstein replay\n",stderr);
        exit(3);
    }
}
static void read_words(Z *p,int n) {
    check(fread(p,sizeof(*p),(size_t)n,stdin)==(size_t)n);
}
static void send_words(const Z *p,int n) {
    check(fwrite(p,sizeof(*p),(size_t)n,stdout)==(size_t)n);
    check(fflush(stdout)==0);
}

/* Floor(a/2^s). The arguments have modulus <= 3 u^2 for s=60
 * and <= 6 u for s=1. Shift only nonnegative quantities. */
static Z down(Acc a,int s) {
    if (a>=0) return (Z)(a>>s);
    return -1-(Z)((-1-a)>>s);
}

static int proof(Z b,const Row p,int l,int r,int depth) {
    check(0<=l && l<r && r<=WIDTH && depth<=30);
    check(++visits<=500000);
    int ok=1;
    for (int j=0; j<K; ++j) ok &= p[j]>=b;
    if (ok) {
        ++leaves;
        if (depth>deepest) deepest=depth;
        return 1;
    }
    if (depth==30 || (!l && p[0]<b) || (r==WIDTH && p[K-1]<b)) return 0;
    /* Full triangle. The two outside diagonals are low and high. */
    Row triangle[K];
    memcpy(triangle[0],p,sizeof(Row));
    for (int i=1;i<K;++i)
        for (int j=0;j<K-i;++j)
            triangle[i][j]=down((Acc)triangle[i-1][j]+triangle[i-1][j+1],1);
    Row next;
    if (2*l<WIDTH) {
        for (int i=0;i<K;++i) next[i]=triangle[i][0];
        if (!proof(b,next,2*l,2*r<WIDTH ? 2*r : WIDTH,depth+1)) return 0;
    }
    if (2*r>WIDTH) {
        for (int i=0;i<K;++i) next[i]=triangle[K-i-1][i];
        if (!proof(b,next,2*l>WIDTH ? 2*l-WIDTH : 0,2*r-WIDTH,depth+1)) return 0;
    }
    return 1;
}
static void inspect(int n) {
    Z terms[LIMIT][4], b;
    read_words(&b,1);
    check(b<=0 && b>=-3*u);
    unsigned char mark[SIZE+1]={0};
    for (int i=0;i<=SIZE;i+=WIDTH) mark[i]=1;
    Acc norm=0;
    for (int j=0;j<n;++j) {
        Z *q=terms[j];
        read_words(q,4);
        check(0<=q[0] && q[0]<loaded && 0<=q[2] && q[2]<q[3] && q[3]<=SIZE);
        mark[q[2]]=1;
        mark[q[3]]=1;
        norm+=q[1]<0 ? -(Acc)q[1] : q[1];
    }
    check(norm<=u);
    int s=-1;
    for (int i=0;i<=SIZE;++i) if (mark[i]) {
        edge[++s]=i;
        idx[i]=s;
    }
    check(s>=BINS && s<=SIZE && edge[0]==0 && edge[s]==SIZE);
    memset(sum,0,(size_t)s*sizeof(*sum));
    for (int j=0;j<n;++j) {
        const Z *q=terms[j];
        for (int h=idx[q[2]];h<idx[q[3]];++h) {
            const Z *c=data[q[0]][edge[h]/WIDTH];
            for (int i=0;i<K;++i) sum[h][i]+=(Acc)q[1]*c[i];
        }
    }
    visits=leaves=deepest=0;
    int passed=1;
    for (int h=0;h<s;++h) {
        Row p;
        for (int i=0;i<K;++i) p[i]=down(sum[h][i],60);
        int start=edge[h]-edge[h]%WIDTH;
        if (!proof(b,p,edge[h]-start,edge[h+1]-start,0)) {
            passed=0;
            break;
        }
    }
    Z stats[]={passed,s,visits,leaves,deepest};
    send_words(stats,5);
}
int main(void) {
    for (;;) {
        Z n;
        read_words(&n,1);
        if (n==-1) return 0;
        check(n>=0 && n<=LIMIT);
        if (n) {
            inspect((int)n);
        } else {
            check(loaded<COLUMNS);
            for (int i=0;i<BINS;++i) {
                read_words(data[loaded][i],K);
                for (int j=0;j<K;++j) {
                    Z z=data[loaded][i][j];
                    check(-3*u<=z && z<=3*u);
                }
            }
            ++loaded;
        }
    }
}
