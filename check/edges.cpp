// Exact tests of Sections 2 to 4 on special and random centrally symmetric polytopes of dimension 2 to 7.
// Integer arithmetic only. The coordinates have absolute value at most 6, so 64 and 128 bits are enough.
// Usage: ./edges [factor], where the factor multiplies the number of random polytopes.
// On each polytope the program checks
//   Theorem 1 with its equality cases, inequality (5), Lemma 9, Lemma 11, Proposition 12 for up to 61 bases,
//   Lemma 14 for every label, Lemma 15 where its proof applies (degree d+s with s <= 2 and d+s > 4(s+1)),
//   Lemma 8 for random subspaces spanned by vertices,
//   and for d+1 labels the count of Lemma 13 and the face numbers of capped cross-polytopes for 2 <= k <= d-2.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <random>
#include <string>
using namespace std;
typedef long long ll; typedef __int128 LL; typedef vector<ll> V;
typedef unsigned long long M;            // vertex sets; vertex 2i = +x_i, 2i+1 = -x_i
#define CHECK(c) do{ if(!(c)){ printf("FAILED line %d: %s\n",__LINE__,#c); dump(); exit(1);} }while(0)
static vector<V> cur; static int curd;
void dump(){ printf("d=%d\n",curd); for(auto&x:cur){for(ll c:x)printf("%lld ",c);puts("");} }
int pop(M m){return __builtin_popcountll(m);}

int rankOf(vector<V> a){ // fraction-free
  int r=0,n=a.size(); if(!n)return 0; int m=a[0].size(); ll prev=1;
  for(int c=0;c<m&&r<n;c++){int p=-1;for(int i=r;i<n;i++)if(a[i][c]){p=i;break;} if(p<0)continue; swap(a[p],a[r]);
    for(int i=r+1;i<n;i++){for(int j=c+1;j<m;j++)a[i][j]=(ll)(((LL)a[i][j]*a[r][c]-(LL)a[i][c]*a[r][j])/prev); a[i][c]=0;} prev=a[r][c]; r++;}
  return r;}
// adjugate-type solve: returns det and matrix N with X^{-1} = N/det, X rows = given points
bool inverse(const vector<V>&X, vector<V>&N, ll&det){
  int d=X.size(); vector<vector<LL>> a(d,vector<LL>(2*d,0)); for(int i=0;i<d;i++){for(int j=0;j<d;j++)a[i][j]=X[i][j]; a[i][d+i]=1;}
  LL prev=1; int sg=1;
  for(int c=0;c<d;c++){int p=-1;for(int i=c;i<d;i++)if(a[i][c]!=0){p=i;break;} if(p<0)return false; if(p!=c){swap(a[p],a[c]);sg=-sg;}
    for(int i=0;i<d;i++)if(i!=c){for(int j=0;j<2*d;j++)if(j!=c)a[i][j]=(a[i][j]*a[c][c]-a[i][c]*a[c][j])/prev; a[i][c]=0;} prev=a[c][c];}
  // now each row i: a[i][i]=prev for all? (Bareiss-Jordan) yes
  det=(ll)prev; N.assign(d,V(d)); for(int i=0;i<d;i++)for(int j=0;j<d;j++)N[i][j]=(ll)a[i][d+j]; return true;}

struct Poly{int d,p; vector<V> x; vector<M> facets; bool full;
  vector<char> vert; // is label i a vertex pair
  Poly(const vector<V>&x_,int d_):d(d_),p(x_.size()),x(x_){ build(); }
  void build(){ set<M> F; full=false; vector<int> c(d);
    if(p<d)return; for(int i=0;i<d;i++)c[i]=i;
    while(true){ vector<V> X(d); for(int i=0;i<d;i++)X[i]=x[c[i]]; vector<V> N; ll det;
      if(inverse(X,N,det)){ full=true; ll ad=llabs(det);
        for(int s=0;s<(1<<(d-1));s++){ V y(d,0); for(int j=0;j<d;j++){ ll sg=(j<d-1&&(s>>j&1))?-1:1; for(int i=0;i<d;i++)y[i]+=sg*N[i][j]; } // X y = det*sigma
          M m=0; bool ok=true; for(int l=0;l<p&&ok;l++){ ll v=0; for(int i=0;i<d;i++)v+=y[i]*x[l][i]; if(llabs(v)>ad)ok=false; else if(v==det)m|=1ULL<<(2*l); else if(v==-det)m|=1ULL<<(2*l+1);}
          if(ok){ M o=0; for(int l=0;l<p;l++){ if(m>>(2*l)&1)o|=1ULL<<(2*l+1); if(m>>(2*l+1)&1)o|=1ULL<<(2*l);} F.insert(m);F.insert(o);} } }
      int i=d-1; while(i>=0&&c[i]==p-d+i)i--; if(i<0)break; c[i]++; for(int j=i+1;j<d;j++)c[j]=c[j-1]+1; }
    facets.assign(F.begin(),F.end());
    vert.assign(p,0); for(int l=0;l<p;l++){ M v=1ULL<<(2*l); vert[l]=(cl(v)==v);} }
  M cl(M s)const{ M r=~0ULL; bool any=false; for(M f:facets)if((f&s)==s){r&=f;any=true;} return any?r:~0ULL; }
  bool allVert()const{ for(char c:vert)if(!c)return false; return full; }
  // all proper faces with dimension, by closing under intersections with facets; dim by rank-1
  map<M,int> lattice()const{ map<M,int> L; vector<M> st(facets.begin(),facets.end()); for(M f:st)L[f]=-2;
    while(!st.empty()){M f=st.back();st.pop_back(); for(M g:facets){M h=f&g; if(h&&!L.count(h)){L[h]=-2;st.push_back(h);}}}
    for(auto&kv:L){vector<V> a; for(int l=0;l<p;l++)if(kv.first>>(2*l)&3)a.push_back(x[l]); kv.second=rankOf(a)-1;} return L;}
};
static map<string,long> stat_; static mt19937 rng(20261228);
static ll binom(int n,int k){ if(k<0||k>n)return 0; ll r=1; for(int i=0;i<k;i++)r=r*(n-i)/(i+1); return r;}

int edges(const Poly&P, vector<vector<char>>&E){int n=2*P.p,e=0;E.assign(n,vector<char>(n,0));
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(a/2!=b/2){M s=(1ULL<<a)|(1ULL<<b); if(P.cl(s)==s){E[a][b]=E[b][a]=1;e++;}} return e;}

// tests; returns edge count
int test(const vector<V>&pts,int d,bool deep){ cur=pts;curd=d; Poly P(pts,d); int p=P.p,r=p-d,n=2*p; CHECK(P.allVert());
  vector<vector<char>>E; int e=edges(P,E); vector<int>deg(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++)deg[a]+=E[a][b];
  CHECK(e>=2*d*(d-1));
  if(e==2*d*(d-1)){ if(d>=4)CHECK(p==d); if(d==3)CHECK(p==3||(p==4&&P.facets.size()==6)); if(d==2)CHECK(p==2); stat_["edge minimum attained d="+to_string(d)+" p="+to_string(p)]++; }
  if(!deep)return e;
  map<M,int>L=P.lattice(); vector<M>poly; for(auto&kv:L)if(kv.second==2&&(int)pop(kv.first)>=4)poly.push_back(kv.first);
  if(d<3)return e;
  int D=0; for(M f:poly)D+=pop(f)-3;
  CHECK(e+D>=2*d*(p-1)); if(d==3)CHECK(e+D==2*d*(p-1)); if(e+D==2*d*(p-1))stat_["toric inequality tight"]++;
  // vectors of polygon diagonals at each vertex
  vector<vector<pair<int,int>>> diag(n); // (endpoint, polygon index)
  for(size_t i=0;i<poly.size();i++)for(int a=0;a<n;a++)if(poly[i]>>a&1){int c=0;for(int b=0;b<n;b++)if(b!=a&&(poly[i]>>b&1)&&!E[a][b]){diag[a].push_back({b,(int)i});c++;} CHECK(c==pop(poly[i])-3);}
  for(int a=0;a<n;a++){ set<int>S; for(auto&q:diag[a]){CHECK(S.insert(q.first).second); CHECK(q.first!=(a^1));}
    int k=deg[a],s=k-d; CHECK(s>=0); int b=0,t=0; for(int l=0;l<p;l++)if(l!=a/2){ bool e0=E[a][2*l],e1=E[a][2*l+1]; if(e0&&e1)b++; else if(e0&&S.count(2*l+1))t++; else if(e1&&S.count(2*l))t++; }
    int bound=3*s+(2*s>=d-3?3:0); CHECK(2*b+t<=bound); if(2*b+t==bound)stat_["2b+t bound tight"]++; }
  // every basis
  vector<int>c(d);for(int i=0;i<d;i++)c[i]=i; long bases=0;
  if(r>0)while(true){ vector<V>B; for(int i:c)B.push_back(pts[i]); if(rankOf(B)==d){ bases++; vector<char>ext(p,1); for(int i:c)ext[i]=0;
      const int U=5040*11; ll sum=0; for(int a=0;a<n;a++)if(ext[a/2]){ ll cx=0;int ones=0; for(auto&q:diag[a]){int m=0;for(int b=0;b<n;b++)if(poly[q.second]>>b&1)m+=ext[b/2]; CHECK(m>=pop(poly[q.second])-3); CHECK(U%m==0); cx+=U/m; ones+=(m==1);} CHECK(ones<=3); if(ones==3)stat_["three diagonals of weight one"]++;
          sum+=cx; int s=deg[a]-d; int mn=min(d-s,s+(2*s>=d-3?3:0)); CHECK(2*cx<=(ll)U*(2*r+1+mn)); if(2*cx==(ll)U*(2*r+1+mn))stat_["cost bound tight"]++; }
      CHECK(sum==(ll)U*D); }
    int i=d-1; while(i>=0&&c[i]==p-d+i)i--; if(i<0)break; c[i]++; for(int j=i+1;j<d;j++)c[j]=c[j-1]+1; if(bases>60)break; }
  // deletion lemma
  if(d>=4&&p>d)for(int l=0;l<p;l++){ vector<V>Q; for(int i=0;i<p;i++)if(i!=l)Q.push_back(pts[i]); if(rankOf(Q)<d)continue; Poly R(Q,d); CHECK(R.allVert()); vector<vector<char>>E2; int e2=edges(R,E2); int k=deg[2*l],s=k-d; int LL_=0; for(M f:poly)if(f>>(2*l)&1)LL_++;
      CHECK(e>=e2+2*(k-LL_-s*(s+1)/2)); stat_["deletions tested"]++; if(e==e2+2*(k-LL_-s*(s+1)/2))stat_["deletion bound tight"]++;
      if(s<=2&&k>4*(s+1)){CHECK(LL_<=p-1-k+3*s); stat_["marks lemma tested s="+to_string(s)]++; if(LL_==p-1-k+3*s)stat_["marks lemma tight s="+to_string(s)]++;} }
  // faces through a vertex avoiding a subspace spanned by few labels; second value and star condition
  { vector<vector<M>> byrank(d+1); for(auto&kv:L)byrank[kv.second+1].push_back(kv.first);
    for(int tries=0;tries<4;tries++){ int m=1+rng()%d; vector<int>q(p);for(int i=0;i<p;i++)q[i]=i; for(int i=p-1;i>0;i--)swap(q[i],q[rng()%(i+1)]); vector<V>W; for(int i=0;i<m&&i<p;i++)W.push_back(pts[q[i]]); int a=rankOf(W); M inU=0; for(int l=0;l<p;l++){auto W2=W;W2.push_back(pts[l]); if(rankOf(W2)==a)inU|=3ULL<<(2*l);}
      for(int k=2;k<=d;k++)for(int v=0;v<2;v++){int vv=2*q[0]+v; ll cnt=0; for(M f:byrank[k])if((f>>vv&1)&&(f&inU)==(1ULL<<vv))cnt++; CHECK(cnt>=binom(d-a,k-1)); } stat_["tangent cone lemma tested"]++; }
    // necessity of the star condition for the second value, any k<=d-2, p=d+1
    if(p==d+1){ // relation: coefficients = signed minors, find by solving
      vector<ll> a(p); for(int i=0;i<p;i++){ vector<V>X;for(int j=0;j<p;j++)if(j!=i)X.push_back(pts[j]); vector<V>N;ll det; a[i]=inverse(X,N,det)?llabs(det):0; }
      ll S=0;for(ll v:a){S+=v;} for(ll v:a)CHECK(2*v<S);
      bool star=false; for(int i=0;i<p;i++){bool g=true;for(int j=0;j<p;j++){ if(a[j]==0)g=false; if(j!=i&&2*(a[i]+a[j])<S)g=false;} star|=g;}
      for(int k=2;k<=d-2;k++){ ll f=byrank[k].size(); ll sec=(1LL<<k)*binom(d,k)+2*binom(d,k-1); if(star)CHECK(f==sec); }
      if(star)stat_["star condition d="+to_string(d)]++;
      if(d>=4){ bool nz=true; for(ll v:a)nz&=(v!=0); if(nz){CHECK(e>=2*d*d); CHECK((e==2*d*d)==star);} }
      if(d>=6)CHECK(e>=2*d*d);
      if(d>=7)CHECK((e==2*d*d)==star);
    }
  }
  return e; }

bool reduce(vector<V>&x,int d){ // drop points that are not vertices; false if not full-dimensional
  set<V>S; vector<V>y; for(auto v:x){ int i=0; while(i<d&&!v[i])i++; if(i==d)continue; if(v[i]<0)for(ll&c:v)c=-c; if(S.insert(v).second)y.push_back(v);} 
  if((int)y.size()<d||rankOf(y)<d)return false; Poly P(y,d); x.clear(); for(int i=0;i<P.p;i++)if(P.vert[i])x.push_back(y[i]); return true;}
int main(int argc,char**argv){ int scale=argc>1?atoi(argv[1]):1; map<pair<int,int>,pair<int,long>> mn;
  auto run=[&](vector<V>x,int d,bool deep){ if(!reduce(x,d))return; int e=test(x,d,deep); auto key=make_pair(d,(int)x.size()); auto it=mn.find(key); if(it==mn.end())mn[key]={e,1}; else{it->second.first=min(it->second.first,e);it->second.second++;} };
  // all antipodal subsets of {-1,0,1}^3
  { vector<V>c; for(int a=0;a<27;a++){V v={a%3-1,a/3%3-1,a/9-1}; int i=0; while(i<3&&!v[i])i++; if(i<3&&v[i]>0)c.push_back(v);} for(int m=1;m<(1<<13);m++){vector<V>x;for(int i=0;i<13;i++)if(m>>i&1)x.push_back(c[i]); run(x,3,true);} }
  // cubes, bipyramids and prisms over them
  for(int d=2;d<=6;d++)for(int w=0;w<(1<<d);w++){ vector<V>x={{1}}; for(int i=1;i<d;i++){ vector<V>y; if(w>>i&1){for(auto v:x){v.push_back(0);y.push_back(v);} V t(i+1,0);t[i]=1;y.push_back(t);} else for(auto v:x)for(int s=-1;s<=1;s+=2){auto u=v;u.push_back(s);y.push_back(u);} x=y;} if(x.size()<=12&&!(w&1))run(x,d,true); }
  // cross-polytope with one more pair t(1,...,1)=(1/m)(1,...,1), scaled
  for(int d=3;d<=7;d++)for(int m=2;m<d;m++){ vector<V>x; for(int i=0;i<d;i++){V v(d,0);v[i]=m;x.push_back(v);} x.push_back(V(d,1)); run(x,d,true);} 
  int cnt[8]={0,0,300,1500,2500,1500,500,60};
  for(int d=2;d<=7;d++)for(int it=0;it<cnt[d]*scale;it++){ int extra=rng()%(d<=3?6:d==4?6:d==5?5:d==6?3:2)+1,kind=rng()%4; vector<V>x; 
    if(kind<2)for(int i=0;i<d;i++){V v(d,0);v[i]=1+(kind==1?rng()%2:0);x.push_back(v);} else for(int i=0;i<d;i++){V v(d);for(ll&c:v)c=(ll)(rng()%3)-1;x.push_back(v);} 
    for(int i=0;i<extra;i++){V v(d); int R=kind==3?2:1; int z=rng()%3; for(ll&c:v){c=(ll)(rng()%(2*R+1))-R; if(z==0&&!c)c=1;} x.push_back(v);} run(x,d,true); }
  puts("fewest edges met, by dimension and number of antipodal pairs"); for(auto&k:mn)printf("d=%d pairs=%d polytopes=%ld edges>=%d (cross-polytope %d)\n",k.first.first,k.first.second,k.second.second,k.second.first,2*k.first.first*(k.first.first-1));
  for(auto&k:stat_)printf("%s: %ld\n",k.first.c_str(),k.second); puts("all inequalities hold"); }
